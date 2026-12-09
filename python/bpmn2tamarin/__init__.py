"""bpmn2tamarin: translates BPMN 2.0 collaborations into Tamarin theories of layer 6."""

from .emit import emit
from .model import Collaboration
from .parse import BpmnError, UnsupportedElement, parse_file, parse_string
from .validate import SubsetViolation, validate

__all__ = ["emit", "Collaboration", "BpmnError", "UnsupportedElement", "SubsetViolation",
           "parse_file", "parse_string", "validate", "translate"]
__version__ = "0.1.0"


def translate(text: str, theory_name: str) -> str:
    """Parse, validate and emit in one step."""
    c = parse_string(text)
    validate(c)
    return emit(c, theory_name)
