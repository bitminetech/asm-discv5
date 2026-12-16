import ImportedProofs.Discv5SendMessage.X86_64Across

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}

open PacketEncode.X86_64 (fixedRegs)
open Discv5.Bucket.X86_64 (offset_in)

variable {initial t : Cpu}

structure Resident (l : Layout) (code : Address → Prop)
    (initial s : Cpu) : Prop where
  fields : fixedRegs s = fixedRegs initial
  kept : Preserved l code (byteView (frameState initial).mem) (byteView s.mem)

theorem Resident.advance (h : Resident l code initial s)
    (fields : fixedRegs t = fixedRegs s)
    (keep : Preserved l code (byteView s.mem) (byteView t.mem)) : Resident l code initial t :=
  ⟨fields.trans h.fields,h.kept.trans keep⟩

theorem Resident.unchanged (h : Resident l code initial s)
    (fields : fixedRegs t = fixedRegs s)
    (same : (byteView t.mem) = (byteView s.mem)) : Resident l code initial t :=
  ⟨fields.trans h.fields,by rw [same]; exact h.kept⟩

theorem Resident.loaded (h : Resident l code initial s)
    (entry : SaveEntry initial)
    (image : ∀ q, (callerCode initial).Contains q → code q) :
    ImageLoaded initial.rip s.mem := by
  have saved := afterPush_image entry 6 (by decide)
  change memoryImage initial.rip s.mem = Image.x86_64
  change memoryImage initial.rip (frameState initial).mem = Image.x86_64 at saved
  rw [← saved]
  unfold memoryImage
  apply List.map_congr_left
  intro k hk
  apply congrArg UInt8.ofBitVec
  exact h.kept.image _ (image _ (offset_in entry.codeValid (List.mem_range.mp hk)))

end Discv5.SendMessage.X86_64
