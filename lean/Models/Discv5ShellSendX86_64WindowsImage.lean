import Models.Discv5ShellSendX86_64Decode

namespace Discv5.ShellSend.X86_64.Windows

open X86

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

inductive Import where
  | sendto
  | lastError
  deriving DecidableEq

/-- COFF REL32 fields in the wrapper, after linking the audited PE node. -/
def wrapperImage : List UInt8 :=
  windowsImage.take 78 ++ [0xe8, 0x0d, 0xfc, 0xff, 0xff] ++
  (windowsImage.drop 83).take 40 ++ [0xe8, 0x60, 0x0d, 0, 0] ++
  (windowsImage.drop 128).take 5 ++ [0xe8, 0x26, 0x0d, 0, 0] ++
  windowsImage.drop 138

def thunkImage : Import → List UInt8
  | .sendto => [0xff, 0x25, 0x02, 0x14, 0, 0]
  | .lastError => [0xff, 0x25, 0xf2, 0x13, 0, 0]

def image := wrapperImage ++ thunkImage .sendto ++ thunkImage .lastError

def childPC (base : Val) := base - 0x3a0
def callOffset : Import → Nat
  | .sendto => 123
  | .lastError => 133

def rel32 : Import → Val
  | .sendto => 0xd60
  | .lastError => 0xd26

def slotDisp : Import → Val
  | .sendto => 0x1402
  | .lastError => 0x13f2

def returnPC (base : Val) (name : Import) := base + BitVec.ofNat 64 (callOffset name) + 5
def thunkPC (base : Val) (name : Import) := returnPC base name + rel32 name
def slotPC (base : Val) (name : Import) := thunkPC base name + 6 + slotDisp name

def thunkInstr (name : Import) : Instr :=
  ⟨.jmp (.indirect (.mem {ripRel := true, disp := slotDisp name})), 6⟩

abbrev WrapperSite := Slot .windows

def siteBytes (i : WrapperSite) := (wrapperImage.drop windowsOffsets[i.val]!).take (width i)

def siteInstr (i : WrapperSite) : Instr :=
  (decodeUser (siteBytes i)).getD ⟨.nop none, 1⟩

theorem wrapper_covered : ∀ i : WrapperSite,
    decodeUser (siteBytes i) = some (siteInstr i) ∧ (siteInstr i).len = width i := by
  decide +kernel

theorem wrapper_complete :
    (List.finRange windowsOffsets.length).flatMap siteBytes = wrapperImage ∧
    wrapperImage.length = 166 ∧ image.length = 178 := by decide +kernel

theorem only_relocations : ∀ i : WrapperSite,
    i.val ≠ 19 → i.val ≠ 30 → i.val ≠ 33 → siteBytes i = bytesAt i := by
  decide +kernel

theorem child_call :
    decodeUser (wrapperImage.drop 78) = some ⟨.call (.rel (-0x3f3)), 5⟩ := by decide +kernel

theorem child_target (base : Val) : base + 78 + 5 + (-0x3f3) = childPC base := by
  simp only [childPC, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem imports_decode (name : Import) :
    decodeUser (wrapperImage.drop (callOffset name)) = some ⟨.call (.rel (rel32 name)), 5⟩ ∧
    decodeUser (thunkImage name) = some (thunkInstr name) := by
  cases name <;> decide +kernel

theorem linked_offsets (base : Val) :
    thunkPC base .sendto = base + 0xde0 ∧ thunkPC base .lastError = base + 0xdb0 ∧
    slotPC base .sendto = base + 0x21e8 ∧ slotPC base .lastError = base + 0x21a8 := by
  simp only [slotPC, thunkPC, returnPC, BitVec.add_assoc]
  exact ⟨rfl, rfl, rfl, rfl⟩

end Discv5.ShellSend.X86_64.Windows
