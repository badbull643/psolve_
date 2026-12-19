"""PSolver V2. A persistent vocabulary on the checked V1 worker."""
import v1
import vocabulary


class Session(v1.Session):
    command = 'v2'
    default_mode = 'full'
    modes = ('full', 'names', 'flat', 'recall', 'frozen')

    def configure(self, state, mode):
        # The controls retain verified recipes and the full solver portfolio.
        worker = {'full': 'sustain', 'frozen': 'frozen'}.get(mode, 'names-only')
        return worker, vocabulary.Library(state.get('vocabulary', vocabulary.initial()), mode)


def main(argv):
    return v1.main(argv, Session)
