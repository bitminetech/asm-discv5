import Models.Discv5ShellOpenARM64LinuxImage
import Requirements.Discv5ShellSockaddrARM64
import Requirements.Discv5ShellEndpointARM64

namespace Discv5.ShellOpen.ARM64.Linux

open Arm64 Discv5.Baseline

abbrev Slot := Fin 85

def pcAt (base : Address) (i : Slot) : Address := base + BitVec.ofNat 64 (i.val * 4)
def sockaddrBase (base : Address) : Address := base - 0x1e0
def endpointBase (base : Address) : Address := base - 0x140
def decoded (i : Slot) : Option Instr := decode words[i.val]!
def program (base : Address) (boundary : State → State) : Program :=
  Program.ofWords base words [] boundary

def ImageLoaded (base : Address) (m : Memory) : Prop :=
  ∀ i : Slot, let pc := pcAt base i
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = words[i.val]!

theorem decode_all : ∀ i : Slot, (decoded i).isSome = true := by decide +kernel

theorem syscall_sites : ∀ i : Slot, decoded i = some (.system false 0) ↔
    i = 30 ∨ i = 44 ∨ i = 55 ∨ i = 64 ∨ i = 75 := by decide +kernel

theorem children : decoded 50 = some (.bl (-680)) ∧ decoded 69 = some (.bl (-596)) := by
  decide +kernel

theorem fetch_word {base : Address} {mem : Memory} (loaded : ImageLoaded base mem)
    (i : Slot) (boundary : State → State) :
    (program base boundary).fetchMem mem (pcAt base i) = decoded i := by
  obtain ⟨aligned, exec, word⟩ := loaded i
  have absent : (program base boundary).externAt? (pcAt base i) = none := rfl
  simp only [Program.fetchMem, absent, Option.isSome_none, Bool.false_eq_true, ite_false,
    aligned, ne_self_iff_false, exec, Bool.not_true, word, decoded]

end Discv5.ShellOpen.ARM64.Linux
