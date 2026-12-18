import Models.Discv5ShellOpenWindows
import Models.Discv5ShellOpenX86_64WindowsImage

namespace Discv5.ShellOpen.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.ShellOpen.Windows

set_option maxHeartbeats 5000000

abbrev Slot := Fin 116
def widths : List Nat := chunks.map List.length
def bytesAt (i : Slot) : List UInt8 := (body.drop offsets[i.val]!).take widths[i.val]!
def instruction (i : Slot) : Instr := (decode (bytesAt i)).getD ⟨.nop none, 1⟩

theorem body_size : body.length = 510 := by decide +kernel
theorem covered : offsets.length = 117 ∧ offsets[116]! = body.length := by decide +kernel
theorem decoded : ∀ i : Slot, decode (bytesAt i) = some (instruction i) := by decide +kernel
theorem image_width : ∀ i : Slot, (instruction i).len = widths[i.val]! := by decide +kernel
theorem children :
    instruction 70 = ⟨.call (.rel (-757)), 5⟩ ∧
    instruction 86 = ⟨.call (.rel (-684)), 5⟩ := by decide +kernel

def stub : Operation → Val → Val
  | .startup => startupPC
  | .socket => socketPC
  | .setOption => optionPC
  | .ioctl => ioctlPC
  | .bind => bindPC
  | .name => namePC
  | .lastError => errorPC
  | .close => closePC
  | .cleanup => cleanupPC

def stubBytes : Operation → List UInt8
  | .startup => startupThunk
  | .socket => socketThunk
  | .setOption => optionThunk
  | .ioctl => ioctlThunk
  | .bind => bindThunk
  | .name => nameThunk
  | .lastError => errorThunk
  | .close => closeThunk
  | .cleanup => cleanupThunk

def displacement : Operation → Val
  | .startup => 0x1458
  | .socket => 0x1488
  | .setOption => 0x1470
  | .ioctl => 0x1448
  | .bind => 0x1420
  | .name => 0x1420
  | .lastError => 0x13e8
  | .close => 0x13f8
  | .cleanup => 0x13c0

def iatSlot (base : Val) (op : Operation) : Val := stub op base + displacement op

theorem stub_decode (op : Operation) :
    decode (stubBytes op) = some (importInstruction (displacement op)) := by
  cases op <;> decide +kernel

theorem stub_length (op : Operation) : (stubBytes op).length = 6 := by
  cases op <;> rfl

end Discv5.ShellOpen.X86_64.Windows
