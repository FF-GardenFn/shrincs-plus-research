"""Run the census tests that need only the manifest and constructed data."""
import os
from pathlib import Path
import shutil
import sys
import tempfile
import unittest

HERE = Path(__file__).resolve().parent
CENSUS = HERE.parent / 'census'
NEED_BLOCKS = {
    'test_real_blocks_and_sampled_inputs', 'test_merkle_corruption',
    'test_reuse_file_checkpoints_after_join_interruption', 'test_plain_and_xor',
    'test_cli_rejects_damage', 'test_pilot_reuses_evenly_spaced_checkpoints',
}


def cases(group):
    for test in group:
        if isinstance(test, unittest.TestSuite):
            yield from cases(test)
        else:
            yield test


def main():
    with tempfile.TemporaryDirectory(dir=HERE) as tmp:
        blocks = Path(tmp) / 'blocks'
        blocks.mkdir()
        shutil.copyfile(HERE / 'fixtures-MANIFEST.json', blocks / 'MANIFEST.json')
        os.environ['CENSUS_INPUTS'] = tmp
        sys.path.insert(0, str(CENSUS))
        tests = list(cases(unittest.defaultTestLoader.discover(str(CENSUS / 'tests'),
                                                               top_level_dir=str(CENSUS))))
        missing = [t for t in tests if t.id().split('.')[-1] in NEED_BLOCKS]
        if len(missing) != len(NEED_BLOCKS) or len(tests) != 27:
            raise SystemExit('Unexpected test list. Check test discovery and the fixture requirements.')
        for t in missing:
            print('Needs block files', t.id())
        suite = unittest.TestSuite(t for t in tests if t not in missing)
        return not unittest.TextTestRunner(stream=sys.stdout, verbosity=2).run(suite).wasSuccessful()


if __name__ == '__main__':
    sys.exit(main())
