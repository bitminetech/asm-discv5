import ImportedProofs.Discv5SendMessage.FindScope

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open Layout (atOffset)

def payload (l : Layout) (i : Input) : Region :=
  ⟨l.output.base + 24#64,(wire i (material i)).size⟩

def lengthWord (l : Layout) : Region := ⟨l.output.base+16#64,8⟩
def actionWord (l : Layout) := atOffset l.scratch 16 8

def inputByte (l : Layout) (q : Address) : Prop :=
  l.stateArea.Contains q ∨ l.scratch.Contains q

variable {l : Layout} {i : Input} {m : Arm64.Memory} {q : Address}

theorem inputByte.private (h : inputByte l q) : privateArea l q :=
  h.elim (fun st => .inr (.inl st)) (fun sc => .inr (.inr (.inl sc)))

theorem inputByte.stack (v : l.Valid i) (h : inputByte l q) : ¬l.stack.Contains q :=
  fun st => h.elim (fun r => v.stackState q ⟨st,r⟩) (fun r => v.stackScratch q ⟨st,r⟩)

theorem inputByte.actions (v : l.Valid i) (h : inputByte l q) : ¬l.actions.Contains q :=
  fun act => h.elim (fun r => v.stateActions q ⟨r,act⟩) (fun r => v.scratchActions q ⟨r,act⟩)

theorem endpoint_input (v : l.Valid i) (h : l.endpoint.Contains q) : inputByte l q :=
  (Layout.endpoint_read v).contained.imp (fun st => st.2 q h) (fun sc => sc.2 q h)

theorem send_bounds (v : l.Valid i) (ok : PacketReady m l i) :
    l.scratch.base.toNat + 8080 ≤ 2^64 ∧
    Within (actionWord l) l.scratch ∧ (actionWord l).base.toNat % 8 = 0 ∧
    Within (lengthWord l) l.scratch ∧ Within (payload l i) l.scratch := by
  have room := v.room
  have enough : l.scratch.base.toNat + l.scratch.bytes ≤ 2^64 := v.scratch.1
  have out := (Layout.output_region v).2.1
  have length := ok.length
  have limit := ok.limit
  have size : l.output.bytes = 1304 := rfl
  exact ⟨by omega,offset_within v.scratch.1 (by omega) (by decide),
    (offset_aligned (off := 16) (n := 8) v.scratch (by omega) (by decide) (by decide)).2,
    (offset_within (off := 16) (n := 8) out.1 (by omega) (by decide)).trans out,
    (offset_within (off := 24) (n := (wire i (material i)).size) out.1
      (by omega) (by omega)).trans out⟩

theorem send_stack (v : l.Valid i) {n : Nat} (fit : n + n ≤ l.frame.depth)
    (h : (Region.mk (l.childSP - BitVec.ofNat 64 n) n).Contains q ∨
         (Region.mk (l.childSP - BitVec.ofNat 64 (n+n)) n).Contains q) :
    l.frame.stack.Contains q ∧ ¬(Region.mk l.childSP 8).Contains q := by
  have both : (Region.mk (l.childSP - BitVec.ofNat 64 (n+n)) (n+n)).Contains q := by
    have lo := child_lower v fit
    have hi := l.childSP.isLt
    have start (k : Nat) (lower : k ≤ l.childSP.toNat) :
        (l.childSP - BitVec.ofNat 64 k).toNat = l.childSP.toNat-k := by
      rw [BitVec.toNat_sub_of_le]
      · rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
      · rw [BitVec.le_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
        exact lower
    simp only [Region.Contains,start (n+n) lo,start n (by omega)] at h ⊢
    omega
  exact ⟨(draw_stack v fit).2 q both,stack_link_separate v fit both⟩

theorem send_stack_away (v : l.Valid i) (stack : l.frame.stack.Contains q)
    (data : l.stateArea.Contains q ∨ l.scratch.Contains q ∨ l.actions.Contains q) : False := by
  have h := (Layout.frame_stack v).2 q stack
  rcases data with st|sc|act
  · exact v.stackState q ⟨h,st⟩
  · exact v.stackScratch q ⟨h,sc⟩
  · exact v.stackActions q ⟨h,act⟩

end Discv5.SendMessage
