"""Machine build configuration. Locations are in pre-splice (live) coordinates."""
from dataclasses import dataclass


@dataclass(frozen=True)
class Row:
    size: int = 2822

    def __post_init__(self):
        if self.size not in (2822, 2823):
            raise ValueError(self.size)

    @property
    def searched(self):
        return (0, 1) if self.size == 2822 else (0,)

    @property
    def holes(self):
        return tuple((2190, 2325)[i] for i in self.searched) + (2565,)

    @property
    def mixed(self):
        return len(self.searched) == 1

    def cut(self, layer):
        return layer in ((0, 1) if self.mixed else (0, 1, 3))
