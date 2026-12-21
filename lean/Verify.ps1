$ErrorActionPreference = 'Stop'
Push-Location -LiteralPath $PSScriptRoot
try {
    $version = & lean --version
    if ($LASTEXITCODE -ne 0 -or $version -notmatch 'version 4\.24\.0,') {
        throw 'This project requires Lean 4.24.0. See lean-toolchain and README.md.'
    }
    Write-Output $version
    $expected = @(Get-ChildItem -LiteralPath 'Sic4' -Filter '*.lean' -File -Recurse |
        ForEach-Object { 'import ' + ($_.FullName.Substring($PSScriptRoot.Length + 1) -replace '\.lean$','' -replace '[\\/]','.') })
    $expected += @(Get-ChildItem -LiteralPath 'measurements' -Filter '*.lean' -File | ForEach-Object { 'import ' + $_.BaseName })
    $expected += @('import Targets','import FullClassification')
    $actual = @(Get-Content -LiteralPath 'Sic4.lean' -Encoding UTF8 | Where-Object { $_ -match '^import ' })
    if ($expected.Count -eq 0 -or $actual.Count -ne $expected.Count -or
        (Compare-Object -ReferenceObject $expected -DifferenceObject $actual -CaseSensitive)) {
        throw 'Sic4.lean must explicitly import every source module exactly once.'
    }
    Write-Output "Checked $($expected.Count) explicit source imports."
    & lake build Sic4
    if ($LASTEXITCODE -ne 0) { throw 'The Lean build failed.' }
    & lake env lean -DautoImplicit=false -DwarningAsError=true Audit.lean
    if ($LASTEXITCODE -ne 0) { throw 'The statement or axiom audit failed.' }
    Write-Output 'SIC4 build and audit passed.'
}
finally {
    Pop-Location
}
