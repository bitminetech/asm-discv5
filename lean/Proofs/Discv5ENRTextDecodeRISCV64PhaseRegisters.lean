import Proofs.Discv5ENRTextDecodeRISCV64StreamPlatform
import Proofs.Discv5ENRTextDecodeRISCV64CapacityPlatform

namespace Discv5.ENRTextDecode.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.Copy.RISCV64 (Placement)
open Discv5.Bucket.RISCV64 (stack stackPointer)
open Discv5.ENREndpoint.RISCV64 (writeRAM)

theorem capacity_count_keeps (s : Machine) (base length : Address) (r : GPR)
    (r5 : r ≠ .x5) (r10 : r ≠ .x10) :
    r.get (afterCapacityStatus s base length) = r.get s := by
  have a : r.get (afterCapacityLiteral s base) = r.get s := linear_get_other s .x5 r 3 _ r5
  have b : r.get (afterCapacityMultiply s base length) = r.get s :=
    (linear_get_other (afterCapacityLiteral s base) .x5 r (length*3#64) _ r5).trans a
  have bounced : r.get (afterCapacityBounce s base length) = r.get s := by
    unfold afterCapacityBounce
    simpa only [GPR.get_pc, GPR.get_next] using b
  have c : r.get (afterCapacityCount s base length) = r.get s :=
    (linear_get_other (afterCapacityBounce s base length) .x5 r (decodedCount length) _ r5).trans bounced
  exact (linear_get_other (afterCapacityCount s base length) .x10 r 1 _ r10).trans c

theorem capacity_keeps (s : Machine) (base capacity needed : Address) (r : GPR)
    (r6 : r ≠ .x6) (r17 : r ≠ .x17) :
    r.get (capacityFinal s base capacity needed) = r.get s := by
  have a : r.get (capacityLoaded s base capacity) = r.get s := linear_get_other s .x6 r capacity _ r6
  have b : r.get (capacityHeader s base capacity) = r.get s :=
    (linear_get_other (capacityLoaded s base capacity) .x17 r 24 _ r17).trans a
  have c : r.get (capacityFirst s base capacity) = r.get s := (capacity_branch_keeps _ _ _ _ _).trans b
  have d : r.get (capacityPayload s base capacity) = r.get s :=
    (linear_get_other (capacityFirst s base capacity) .x6 r (capacity-24#64) _ r6).trans c
  unfold capacityFinal
  split
  · exact c
  · exact (capacity_branch_keeps _ _ _ _ _).trans d

theorem decoder_initial_frame {p : Placement} {s t : Machine} {base output : Address}
    (frame : RamFrame p s t output) : RamFrame p s (decodeStarted t base output) output := by
  have a : RamFrame p s (defaultDecodeStatus t base) output := frame.writeLinear .x10 5 (base+204#64) rfl
  have b : RamFrame p s (initialOutput t base output) output :=
    a.writeLinear .x20 (output+24#64) (base+208#64) rfl
  have c : RamFrame p s (initialAccumulator t base output) output :=
    b.writeLinear .x21 0 (base+210#64) rfl
  exact c.writeLinear .x22 0 (base+212#64) rfl

theorem decoder_initial_keeps (s : Machine) (base output : Address) (r : GPR)
    (r10 : r ≠ .x10) (r20 : r ≠ .x20) (r21 : r ≠ .x21) (r22 : r ≠ .x22) :
    r.get (decodeStarted s base output) = r.get s := by
  have a : r.get (defaultDecodeStatus s base) = r.get s := linear_get_other s .x10 r 5 _ r10
  have b : r.get (initialOutput s base output) = r.get s :=
    (linear_get_other (defaultDecodeStatus s base) .x20 r (output+24#64) _ r20).trans a
  have c : r.get (initialAccumulator s base output) = r.get s :=
    (linear_get_other (initialOutput s base output) .x21 r 0 _ r21).trans b
  exact (linear_get_other (initialAccumulator s base output) .x22 r 0 _ r22).trans c

theorem decoder_initial_state {s : Machine} {base remaining text output : Address}
    (count : GPR.x19.get s = some remaining) (ptr : GPR.x9.get s = some text) :
    AtDecode (decodeStarted s base output) base remaining text 0 (output+24#64) 0 := by
  have gpr (r : GPR) (r10 : r ≠ .x10) (r20 : r ≠ .x20) (r21 : r ≠ .x21) (r22 : r ≠ .x22) :=
    decoder_initial_keeps s base output r r10 r20 r21 r22
  have a : GPR.x20.get (initialOutput s base output) = some (output+24#64) :=
    linear_get_same (defaultDecodeStatus s base) .x20 (output+24#64) _ (by decide)
  have b : GPR.x20.get (initialAccumulator s base output) = some (output+24#64) :=
    (linear_get_other (initialOutput s base output) .x21 .x20 0 _ (by decide)).trans a
  have o : GPR.x20.get (decodeStarted s base output) = some (output+24#64) :=
    (linear_get_other (initialAccumulator s base output) .x22 .x20 0 _ (by decide)).trans b
  have x21 : GPR.x21.get (decodeStarted s base output) = some 0 :=
    (linear_get_other (initialAccumulator s base output) .x22 .x21 0 _ (by decide)).trans
      (linear_get_same (initialOutput s base output) .x21 0 _ (by decide))
  exact ⟨read_put _ _ _,(gpr .x19 (by decide) (by decide) (by decide) (by decide)).trans count,
    (gpr .x9 (by decide) (by decide) (by decide) (by decide)).trans ptr,x21,
    linear_get_same (initialAccumulator s base output) .x22 0 _ (by decide),o⟩

theorem decoder_final_keeps (p : Placement) (s : Machine) (base remaining text acc output : Address)
    (held : Nat) (digits : List (BitVec 6)) (r : GPR)
    (r6 : r ≠ .x6) (r7 : r ≠ .x7) (r9 : r ≠ .x9) (r17 : r ≠ .x17) (r19 : r ≠ .x19)
    (r20 : r ≠ .x20) (r21 : r ≠ .x21) (r22 : r ≠ .x22) (r28 : r ≠ .x28) :
    r.get (streamFinal p base s remaining text acc output held digits) = r.get s := by
  induction digits generalizing s remaining text acc output held with
  | nil => exact decode_guard_keeps s base remaining r
  | cons digit rest ih =>
    rw [streamFinal]
    exact (ih _ _ _ _ _ _).trans (round_keeps p s base remaining text acc output held digit r
      r6 r7 r9 r17 r19 r20 r21 r22 r28)

private theorem word_get (s : Machine) (a value : Address) (r : GPR) :
    r.get (writeRAM s a 8 value) = r.get s := by
  cases r <;> rfl

theorem publication_keeps (p : Placement) (s : Machine) (base output endPointer : Address) (r : GPR)
    (r5 : r ≠ .x5) (r10 : r ≠ .x10) :
    r.get (metadataPublished p s base output endPointer) = r.get s := by
  have a : r.get (metadataOffset s base) = r.get s := linear_get_other s .x5 r 24 _ r5
  have b : r.get (metadataOffsetWritten p s base output) = r.get s := by
    unfold metadataOffsetWritten
    dsimp only
    rwa [GPR.get_pc,word_get,GPR.get_next]
  have c : r.get (metadataStart p s base output) = r.get s :=
    (linear_get_other (metadataOffsetWritten p s base output) .x5 r (output+24#64) _ r5).trans b
  have d : r.get (metadataCount p s base output endPointer) = r.get s :=
    (linear_get_other (metadataStart p s base output) .x5 r (endPointer-(output+24#64)) _ r5).trans c
  have e : r.get (metadataCountWritten p s base output endPointer) = r.get s := by
    unfold metadataCountWritten
    dsimp only
    rwa [GPR.get_pc,word_get,GPR.get_next]
  exact (linear_get_other (metadataCountWritten p s base output endPointer) .x10 r 0 _ r10).trans e

end Discv5.ENRTextDecode.RISCV64
