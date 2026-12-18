import Models.Discv5ShellOpenWindows
import Requirements.Discv5ShellNowARM64System
import Models.Discv5ShellOpenARM64WindowsImage
import Requirements.Discv5ShellSockaddrARM64
import Requirements.Discv5ShellEndpointARM64

namespace Discv5.ShellOpen.ARM64.Windows

open Arm64 Discv5.Baseline
open Discv5.ShellOpen.Windows

abbrev Slot := Fin 114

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

theorem children : decoded 72 = some (.bl (-768)) ∧ decoded 87 = some (.bl (-668)) := by
  decide +kernel

theorem fetch_word {base : Address} {mem : Memory} (loaded : ImageLoaded base mem)
    (i : Slot) (boundary : State → State) :
    (program base boundary).fetchMem mem (pcAt base i) = decoded i := by
  obtain ⟨aligned, exec, word⟩ := loaded i
  have absent : (program base boundary).externAt? (pcAt base i) = none := rfl
  simp only [Program.fetchMem, absent, Option.isSome_none, Bool.false_eq_true, ite_false,
    aligned, ne_self_iff_false, exec, Bool.not_true, word, decoded]

def imports : List Operation :=
  [.startup, .socket, .setOption, .ioctl, .bind, .name, .lastError, .close, .cleanup]

theorem imported (op : Operation) : op ∈ imports := by cases op <;> decide

def stub : Operation → Address → Address
  | .startup => startupPC
  | .socket => socketPC
  | .setOption => optionPC
  | .ioctl => ioctlPC
  | .bind => bindPC
  | .name => namePC
  | .lastError => errorPC
  | .close => closePC
  | .cleanup => cleanupPC

def stubWords : Operation → List (BitVec 32)
  | .startup => startupThunk
  | .socket => socketThunk
  | .setOption => optionThunk
  | .ioctl => ioctlThunk
  | .bind => bindThunk
  | .name => nameThunk
  | .lastError => errorThunk
  | .close => closeThunk
  | .cleanup => cleanupThunk

def iatOffset : Operation → Address
  | .startup => 0xb88
  | .socket => 0xbc8
  | .setOption => 0xbc0
  | .ioctl => 0xba8
  | .bind => 0xb90
  | .name => 0xba0
  | .lastError => 0xb78
  | .close => 0xb98
  | .cleanup => 0xb70

def iatSlot (op : Operation) (base : Address) : Address :=
  (stub op base &&& 0xfffffffffffff000) + 0x1000 + iatOffset op

theorem stub_decode (op : Operation) :
    (stubWords op).map decode = (importInstructions (iatOffset op)).map some := by
  cases op <;> decide +kernel

def stubInstruction (op : Operation) (i : Fin 3) : Instr :=
  (importInstructions (iatOffset op))[i.val]'(by simp [importInstructions])

theorem stub_word (op : Operation) : ∀ i : Fin 3,
    decode (stubWords op)[i.val]! = some (stubInstruction op i) := by
  cases op <;> decide +kernel

def stubPC (base : Address) (op : Operation) (i : Fin 3) : Address :=
  stub op base + BitVec.ofNat 64 (i.val * 4)

def LoadedStub (base : Address) (m : Memory) (op : Operation) : Prop :=
  ∀ i : Fin 3, let pc := stubPC base op i
    pc.toNat % 4 = 0 ∧ m.canExec pc 4 = true ∧ m.read32 pc = (stubWords op)[i.val]!

theorem fetch_stub {base : Address} {mem : Memory} {op : Operation}
    (loaded : LoadedStub base mem op) (i : Fin 3) :
    (program base id).fetchMem mem (stubPC base op i) = some (stubInstruction op i) := by
  obtain ⟨aligned, exec, word⟩ := loaded i
  have absent : (program base id).externAt? (stubPC base op i) = none := rfl
  simp only [Program.fetchMem, absent, Option.isSome_none, Bool.false_eq_true, ite_false,
    aligned, ne_self_iff_false, exec, Bool.not_true, word, stub_word]

end Discv5.ShellOpen.ARM64.Windows
