"""Build the Lean proofs without emitting C, then run the statement and axiom audit.

Run from lean/ after "lake exe cache get". Only the Python standard library is used.
"""
import argparse
import concurrent.futures as futures
import graphlib
import os
from pathlib import Path
import re
import subprocess
import tempfile


def sources():
    files = [Path('Sic4.lean'), Path('Targets.lean'), Path('FullClassification.lean')]
    files += sorted(Path('Sic4').rglob('*.lean'))
    files += sorted(Path('measurements').glob('*.lean'))
    source = {}
    for path in files:
        root = Path('measurements') if path.parent.name == 'measurements' else Path('.')
        name = '.'.join(path.relative_to(root).with_suffix('').parts)
        if name in source:
            raise ValueError(f'Duplicate module {name}')
        source[name] = (path, root)
    return source


def graph_for(src):
    # The source tree uses one module name per import line.
    deps = {}
    for name, (path, _) in src.items():
        text = path.read_text(encoding='utf-8-sig')
        imports = re.findall(r'^import\s+(\S+)', text, flags=re.MULTILINE)
        if name == 'Sic4' and sorted(imports) != sorted(set(src) - {'Sic4'}):
            raise ValueError('Sic4.lean must import every local module exactly once')
        deps[name] = set(imports).intersection(src)
    if len(src) != 2830:
        raise ValueError('Expected 2,829 imports plus Sic4.lean')
    graph = graphlib.TopologicalSorter(deps)
    graph.prepare()
    return graph


def schedule(graph, jobs, build):
    ready, running = [], {}
    count = 0
    with futures.ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            ready.extend(graph.get_ready())
            while ready and len(running) < jobs:
                name = ready.pop()
                running[pool.submit(build, name)] = name
            finished, _ = futures.wait(running, return_when=futures.FIRST_COMPLETED)
            for future in finished:
                future.result()
                name = running.pop(future)
                graph.done(name)
                count += 1
                print(f'[{count}/2830] {name}', flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', default=1, type=int, help='maximum concurrent Lean processes')
    parser.add_argument('--plan', action='store_true', help='check the import graph only')
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error('use at least one worker')
    src = sources()
    graph = graph_for(src)
    if args.plan:
        while graph.is_active():
            graph.done(*graph.get_ready())
        print('2,829 modules plus Sic4.lean, followed by Audit.lean')
        return
    version = subprocess.check_output(['lean', '--version'], text=True)
    if 'version 4.24.0,' not in version:
        raise SystemExit(version)
    print(version, flush=True)
    if not os.environ.get('LEAN_PATH'):
        raise SystemExit('Run with lake env from the lean directory')
    # Keep Lake's external dependencies and replace the project build path.
    out = Path(tempfile.mkdtemp(dir='.lake', prefix='proofs-')).resolve()
    project = Path('.lake/build/lib/lean').resolve()
    paths = [Path(p).resolve() for p in os.environ['LEAN_PATH'].split(os.pathsep) if p]
    env = os.environ.copy()
    env['LEAN_PATH'] = os.pathsep.join(map(str, [out] + [p for p in paths if p != project]))
    options = ['lean', '-j1', '-DautoImplicit=false', '-DwarningAsError=true']
    print(f'Output directory: {out}', flush=True)

    def build(name):
        path, root = src[name]
        obj = out.joinpath(*name.split('.')).with_suffix('.olean')
        obj.parent.mkdir(parents=True, exist_ok=True)
        cmd = options + ['--root=' + str(root.resolve()), '-o', str(obj), str(path)]
        subprocess.run(cmd, env=env, check=True)
        if not obj.is_file() or not obj.stat().st_size:
            raise RuntimeError(f'Missing output for {name}')

    schedule(graph, args.jobs, build)
    subprocess.run(options + ['Audit.lean'], env=env, check=True)


if __name__ == '__main__':
    main()
