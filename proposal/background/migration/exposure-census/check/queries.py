"""Run all six read-only queries on the small linked example from the census tests."""
import csv
from io import StringIO
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def command(script, *args):
    if script == 'queries/p2pk_keys.py':
        options = ['-B']
    else:
        options = ['-I', '-B']
    env = dict(os.environ, PYTHONPATH=str(ROOT/'census'))
    result = subprocess.run([sys.executable, *options, script, *args], cwd=ROOT, env=env,
                            capture_output=True, text=True)
    if result.returncode:
        sys.exit(result.stderr)
    return result.stdout


def test(directory):
    samples = directory / 'sample'
    (samples/'blocks').mkdir(parents=True)
    shutil.copyfile(ROOT/'check/fixtures-MANIFEST.json', samples/'blocks/MANIFEST.json')
    os.environ['CENSUS_INPUTS'] = str(samples)
    sys.path.insert(0, str(ROOT/'census'))
    from tests.test_linked import make_linked

    blocks = make_linked(directory)
    snapshot = directory/'coins.dat'
    work = directory/'work'
    cli = 'census/census.py'
    command(cli,'snapshot','--work',work,'--snapshot',snapshot,'--bitmap-bits','8')
    # Values assigned directly by make_linked. This replaces only the reference
    # CSV in the test of the database comparison.
    reference = directory/'sample.csv'
    reference.write_text("""output_type,outputs,amount_sats
p2wpkh,1,4
p2pkh,2,26
p2sh,3,48
p2wsh,1,23
p2pk,1,1
multisig,1,2
p2a,1,8
witness_unknown,1,9
nonstandard,1,10
p2tr,1,11
""")
    db = work/'snapshot/coins.db'
    if 'FIRST CHECK PASS' not in command('queries/first_check.py',db,work/'snapshot/meta.json',reference):
        sys.exit('Class totals differ')
    if 'totals: scripts 7 coins 7 ' not in command('queries/coins_per_script.py',db):
        sys.exit('Coin bins differ')
    scan = ('scan','--blocks',blocks,'--workers','2','--work',work)
    command(cli,*scan,'--pilot','1')
    command(cli,*scan)
    command(cli,'tables','--work',work,'--out',directory/'tables')
    if 'all exposed: 6 scripts, 6 coins, 95 sats' not in command('queries/exposed_concentration.py', work):
        sys.exit('Concentration totals differ')
    if 'p2pk: 1 outputs, 1 sats' not in command('queries/p2pk_keys.py',snapshot):
        sys.exit('P2PK totals differ')
    # Three of the later coins reuse scripts in the earlier funding transaction.
    # Only the wrapped key program (21 satoshis) was first paid in 2011.
    for script, field, expected in [
            ('first_paid_all','year_first_paid',{'2010':(6,80), '2011':(1,21)}),
            ('before_or_after','order',{'before':(2,9), 'same block':(4,86)})]:
        actual = {}
        report = command('queries/'+script+'.py',work)
        for row in csv.DictReader(StringIO(report)):
            n,s = actual.get(row[field],(0,0))
            actual[row[field]] = n+int(row['coins']),s+int(row['satoshis'])
        if actual != expected:
            sys.exit(f'{script} differs, saw {actual}')
    print('PASS  six queries, 13 constructed coins, 142 satoshis')
    print('PASS  7 hashed scripts, 6 matched coins, 95 matched satoshis')


if __name__ == '__main__':
    with tempfile.TemporaryDirectory(dir=ROOT/'check') as scratch:
        test(Path(scratch))
