import Extracted

-- A deliberately unrelated input exercises the pipeline before a library exists.
theorem refines (flag : Bool) : Extracted.echo flag = .ok flag := rfl
