import Proofs.Discv5EmitFoundRISCV64LiveCursor
import Proofs.Discv5EmitFoundRISCV64ActionBranch
import Proofs.Discv5MsgFinishRISCV64Stores

namespace Discv5.EmitFound.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement patchWord word_regs patch_word_outside)
open Discv5.MsgFinish.RISCV64 (Gpr run_output_word)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def lengthAddress (p : Placement) (s : Machine) : Address :=
  (outputRegion p s).base + BitVec.ofNat 64 lengthOffset

def storedLength (p : Placement) (s t : Machine) (base : Address) : Machine :=
  put (patchWord (prepared base 25 t) (p.physical (lengthAddress p s)) (cacheLengthWord p s)) .PC (sitePC base 26)

theorem record_length_store {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (fits : Fits p s) (c : LiveCursor p s base 25 t)
    (reserve : t.regs.get? .x19 = some (outputRegion p s).base)
    (encodedSize : t.regs.get? .x18 = some (cacheLengthWord p s)) :
    BodyReplay base (link s) t [event base 25 (lengthAddress p s)] (storedLength p s t base) ∧
      LiveCursor p s base 26 (storedLength p s t base) := by
  let u := prepared base 25 t
  have addr : (outputRegion p s).base + ((48 : BitVec 12).signExtend 64) = lengthAddress p s := rfl
  obtain ⟨span, aligned⟩ := length_slot entry fits
  have grant : ∀ i < 8, CanWrite p s (lengthAddress p s + BitVec.ofNat 64 i) :=
    fun i within => .inr (action_in_buffer entry fits (.inl (span i within)))
  have frame : Frame p s u := c.frame.put .nextPC _ rfl
  have source : Gpr.read u .x18 = some (cacheLengthWord p s) :=
    (read_put_other _ _ _ _ (by decide)).trans encodedSize
  have pointer : u.regs.get? .x19 = some (outputRegion p s).base :=
    (read_put_other _ _ _ _ (by decide)).trans reserve
  have effect : (executeScalar (siteAt 25).scalar).run u =
      .ok (.Retire_Success ()) (patchWord u (p.physical (lengthAddress p s)) (cacheLengthWord p s)) := by
    exact run_output_word (.Regidx 18) 48 (entry.platform.writeWord u frame.stable _ grant aligned)
      aligned pointer addr (Gpr.run_read _ .x18 _ source)
  have next : fallPC base 25 = sitePC base 26 := by
    change base + 60#64 + 4#64 = base + 64#64
    rw [BitVec.add_assoc]
    rfl
  have npc : (patchWord u (p.physical (lengthAddress p s)) (cacheLengthWord p s)).regs.get? .nextPC =
      some (sitePC base 26) := by
    rw [word_regs, ← next]
    exact read_put _ _ _
  have step := step_with_entry entry c.frame (site_mem 25) c.pc effect npc
  have visible : effectiveAddress t (siteAt 25) = lengthAddress p s := by
    change (t.regs.get? .x19).getD 0 + 48#64 = _
    rw [reserve, Option.getD_some]
    rfl
  refine ⟨?_, ⟨(frame.writeWord entry grant aligned).put .PC _ rfl, read_put _ _ _, ?_, ?_⟩⟩
  · simpa only [observed, event, visible] using step
  · unfold storedLength
    rw [read_put_other _ _ _ _ (by decide), word_regs]
    exact (read_put_other _ _ _ _ (by decide)).trans c.stack
  · intro a owns
    have linear := entry.platform.contiguous (lengthAddress p s) grant aligned
    have unchanged := patch_word_outside (s := u) (physical := p.physical (lengthAddress p s))
      (value := cacheLengthWord p s) (addr := p.physical a) (fun i hi => by
        rw [← linear i hi]
        exact stack_buffer_disjoint entry owns (action_in_buffer entry fits (.inl (span i hi))))
    exact unchanged.trans (c.memory a owns)

end Discv5.EmitFound.RISCV64
