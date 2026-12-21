# Verify named theorems and all local declarations in their imported modules.
[CmdletBinding()]
param(
    [Parameter(Mandatory = $true)]
    [ValidateNotNullOrEmpty()]
    [string[]] $Modules,

    [Parameter(Mandatory = $true)]
    [ValidateNotNullOrEmpty()]
    [string[]] $Theorems
)
$ErrorActionPreference = 'Stop'
$originalEncoding = $OutputEncoding
Push-Location -LiteralPath $PSScriptRoot
try {
    $OutputEncoding = [System.Text.UTF8Encoding]::new($false)
    $imports = foreach ($mod in $Modules) {
        if ($mod -cnotmatch '^(Sic4\.[A-Za-z][A-Za-z0-9_]*|FullClassification|Targets)\z' -or
            -not (Test-Path -LiteralPath ($mod.Replace('.', '/') + '.lean') -PathType Leaf)) {
            throw "Expected an existing project module, got $mod"
        }
        "import $mod"
    }
    $checks = foreach ($name in $Theorems) {
        if ($name -cnotmatch "^Sic4(\.[A-Za-z_][A-Za-z0-9_']*)+\z") {
            throw "Expected a qualified Sic4 theorem, got $name"
        }
        "#check $name"
        "#print axioms $name"
    }
    $audit = Get-Content -LiteralPath 'Audit.lean' -Raw -Encoding UTF8
    $start = $audit.IndexOf('-- Check every declaration defined in every imported Sic4 module')
    if ($start -lt 0) { throw 'The dependency audit in Audit.lean could not be located.' }
    $decls = ($Theorems | ForEach-Object { '``' + $_ }) -join ', '
    $quotedModules = ($Modules | ForEach-Object { '`' + $_ }) -join ', '
    $checkType = @"
open Lean in
run_cmd do
  let env <- getEnv
  let targets := #[$quotedModules]
  for decl in #[$decls] do
    let some idx := env.getModuleIdxFor? decl | throwError "Declaration not imported: {decl}"
    let mod := env.header.moduleNames[idx.toNat]!
    unless targets.contains mod do throwError "{decl} is from {mod}, outside the selection"
    unless getOriginalConstKind? env decl == some .thm do throwError "{decl} is not a theorem"
"@
    $checkType = $checkType.Replace('<-', [string][char]0x2190)
    # A selected import has fewer modules than the complete library.
    $selectedAudit = ($audit.Substring($start) -split "`n" | Where-Object { $_ -notmatch 'Missing modules in the complete audit' }) -join "`n"
    $src = (@($imports) + @('import Lean.Util.CollectAxioms') + @($checks) +
        @($checkType, $selectedAudit)) -join "`n"
    & lake build @Modules
    if ($LASTEXITCODE -ne 0) { throw 'The selected build failed.' }
    $src | & lake env lean -DautoImplicit=false -DwarningAsError=true --stdin
    if ($LASTEXITCODE -ne 0) { throw 'The selected theorem or dependency check failed.' }
    Write-Output 'Selected Lean modules and their dependencies passed. Run Verify.ps1 for the entire project.'
}
finally {
    $OutputEncoding = $originalEncoding
    Pop-Location
}
