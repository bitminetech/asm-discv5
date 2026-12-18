import ImportedProofs.Secp256k1ECDH.X86_64.Success
import ImportedProofs.Secp256k1ECDH.X86_64.Output

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta cells_write8_outside)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.X86_64 (counter_frame)

set_option maxHeartbeats 3000000
set_option maxRecDepth 14000

def coordinates (t : Cpu) : Region := ⟨t.regs.get .rsp + 224#64, 64⟩

theorem ReadyToPublish.coordinatesAt {s u t : Cpu} {i} (ready : ReadyToPublish s u t i) :
    coordinates t = regionSlice (stack s) 1144 64 := by
  unfold coordinates regionSlice stack Crypto.HMACSHA256.stackRegion
  rw [ready.sp]
  congr 1; bv_omega

theorem ReadyToPublish.separated {s u t : Cpu} {a : Authority} {i} (ready : ReadyToPublish s u t i)
    (h : Entry s a) : (coordinates t).Disjoint (output s) :=
  fun p hit => h.stackOutput p ⟨h.substack ready.coordinatesAt (by decide) p hit.1, hit.2⟩

theorem ReadyToPublish.tag {s u t : Cpu} {a : Authority} {i} (ready : ReadyToPublish s u t i)
    (h : Entry s a) : (output s).Contains (t.regs.get .r12) := by
  rw [ready.dest]
  simpa [output] using caller_region_contains_offset _ h.outputWrite.extent 0 (by change 0 < 33; decide)

theorem tagged_outside {s t : Cpu} {p : Val} (r : (output s).Valid)
    (out : t.regs.get .r12 = s.regs.get .rdx) (outside : ¬ (output s).Contains p) :
    (taggedMemory t).read p = t.mem.read p := by
  have away : p ≠ t.regs.get .r12 := by
    intro atOutput
    apply outside
    rw [atOutput, out]
    have h := caller_region_contains_offset _ r 0 (by decide : 0 < 33)
    simpa [output] using h
  unfold taggedMemory
  change (t.mem.write (t.regs.get .r12) ((tagValue t).setWidth 8)).read p = _
  exact Mem.read_write_ne _ _ _ _ away

theorem published_outside {s t : Cpu} {p : Val} (r : (output s).Valid)
    (out : t.regs.get .r12 = s.regs.get .rdx) (outside : ¬ (output s).Contains p) :
    (publishedMemory t).read p = t.mem.read p := by
  have keep (mem : Mem) (off : Nat) (fit : off + 8 ≤ 33) (w : Val) :
      (mem.writeSize .q (t.regs.get .r12 + BitVec.ofNat 64 off) w).read p = mem.read p := by
    apply counter_frame
    have extent := regionSlice_valid (output s) off 8 r fit
    have away : ¬ (regionSlice (output s) off 8).Contains p :=
      fun hit => outside (regionSlice_inside _ _ _ r fit p hit)
    simpa only [regionSlice, output, out] using caller_outside_delta _ extent p away
  unfold publishedMemory
  rw [keep _ 25 (by decide), keep _ 17 (by decide), keep _ 9 (by decide), keep _ 1 (by decide)]
  exact tagged_outside r out outside

end Discv5.Imported.Secp256k1ECDH.X86_64
