import Pdf.Grammar

namespace Pdf.Gen

/-- `PDF_IntegerObject`. -/
def integerObject : Grammar :=
  .both (.optional (.either (.one '+' '+') (.one '-' '-'))) (.several .digit)

/-- `PDF_RealObject`. -/
def realObject : Grammar :=
  .both (.optional (.either (.one '+' '+') (.one '-' '-'))) (.either (.both (.one '.' '.') (.several .digit)) (.both (.several .digit) (.both (.one '.' '.') (.many .digit))))

/-- `PDF_Object_Number`. -/
def objectNumber : Grammar :=
  .both (.one '1' '9') (.optional (.several (.one '0' '9')))

/-- `PDF_Generation_Number`. -/
def generationNumber : Grammar :=
  .either (.one '0' '0') (.both (.one '1' '9') (.optional (.several (.one '0' '9'))))

end Pdf.Gen
