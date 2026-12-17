import Proofs.Discv5NodesRecordMutation
import Proofs.Discv5NodesRecordRISCV64Counter
import Proofs.Discv5NodesRecordRISCV64Return

namespace Discv5.NodesRecord.RISCV64
open Discv5.Baseline
open Discv5.OnAddNode.RISCV64 (reader)
open LeanRV64D Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)
open Discv5.NodeAdd.RISCV64 (Kept)

set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

variable {l : Layout} {p : Placement} {base : Address} {s u t : Machine}

open Discv5.Bucket.RISCV64 (patchWord patch_word_frame word_regs)

theorem count_live {idx : Nat} (v : l.Valid) (slot : l.lookupIndex = some idx)
    (n : Address) (cont : Contiguous p l.found.base)
    (normal : ∀ a, l.found.Contains a → p.ordinary (p.physical a)) :
    let t := counted l p base n u
    Live p u t ∧ scanFrame t = scanFrame u ∧ t.regs.get? .x20 = u.regs.get? .x20 := by
  intro t
  let a := put (raised base n u) .nextPC (fallPC base 120)
  let b := patchWord a (p.physical l.found.base) (n+1#64)
  have first := advance_kept (.refl u) (sitePC base 119) .x5 n rfl
  have ka : Kept u a := kept_put (advance_kept first _ _ _ rfl) .nextPC _ rfl
  have kb : Kept a b := ⟨fun _ _ => by unfold b; rw [word_regs],rfl,rfl,rfl,rfl⟩
  have ram := patch_word_frame (ordinary := p.ordinary) (s := a)
    (physical := p.physical l.found.base) (value := n+1#64) (fun j hj => by
      rw [← cont j hj]
      exact normal _ (Layout.found_byte v slot hj))
  refine ⟨⟨kept_put (ka.trans kb) .PC _ rfl,ram⟩,?_,?_⟩
  all_goals
    simp only [scanFrame,spare,t,counted,storedWord,raised]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [word_regs]
    repeat rw [read_put_other _ _ _ _ (by decide)]
    repeat rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem count_frame {idx : Nat} (v : l.Valid) (slot : l.lookupIndex = some idx)
    (keep : Retained l p base s u) (n : Address)
    (cont : Contiguous p l.found.base)
    (distinct : ∀ a b, DataByte l a → l.found.Contains b → p.physical a = p.physical b → a = b)
    (before : peerCount (reader p u) l.lookup ≤ 16)
    (data : (reader p u).word l.found.base = n) :
    let t := counted l p base n u
    Retained l p base s t ∧ RowFrame l (reader p t) (reader p u) ∧
    lookupAt (reader p t) l.lookup = {lookupAt (reader p u) l.lookup with found := n+1#64} := by
  intro t
  obtain ⟨updated,frame⟩ := counted_effect v slot p u base n cont
    (fun a b hit => distinct a b (.inr (.inl ((Layout.lookup_bounds v slot).1.2 a hit)))) before data
  refine ⟨⟨fun a out => (frame a ?_).trans (keep.cells a out)⟩,?_,updated⟩
  · intro b hit eq
    exact (out b eq).state ⟨found_state v slot b hit,.inr (.inr ⟨_,slot,.inl hit⟩)⟩
  · intro a hit away
    apply congrArg (fun o : Option (BitVec 8) => o.getD 0) (frame (p.physical a) _)
    intro b hb eq
    exact away ⟨idx,slot,.inl ((distinct a b hit hb eq).symm ▸ hb)⟩

end Discv5.NodesRecord.RISCV64
