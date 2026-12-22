import ImportedProofs.Secp256k1Sign.WhoResend
import ImportedProofs.Discv5RequestDispatch.Patch

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open PacketEncode (Bytes SameBytes)
open RequestDispatch (Space Patch Store Edit cell record record_inside inside_table challenge_within
  deadline_change requestTable)
open SendMessage (offset_nat)

set_option maxRecDepth 38000
set_option maxHeartbeats 2300000

structure Answered (i : Input) (j : Fin 32) (m : Memory) : Prop extends ResendView i j m where
  challenge : Bytes m (request i j.val + 112) (nonce i).toList
  deadline : m.read64 (request i j.val + 128) = i.send.now + 1000
  fixed : ∀ b < 152, b < 112 ∨ (125 ≤ b ∧ b < 128) ∨ 136 ≤ b →
    m.read8 (cell i.layout j b) = i.mem.read8 (cell i.layout j b)

variable {i : Input} {j : Fin 32} {m n r t : Memory} {code : Address → Prop}
  {ctx : SendMessage.Input}

theorem answer (g : Space i.layout ctx code)
    (table : SameBytes i.mem m (requestTable i.layout))
    (seq : SameBytes i.mem m (RequestDispatch.sequence i.layout))
    (source : Bytes m i.layout.nonce.base (nonce i).toList)
    (copy : RequestDispatch.Copied i.layout code (request i j.val + 112) i.layout.nonce.base 12 m n)
    (mark : Patch i.layout code n r j 124 1 2)
    (now : r.read64 (i.layout.scratch.base + 24) = i.send.now)
    (expire : Patch i.layout code r t j 128 8 (r.read64 (i.layout.scratch.base + 24) + 1000)) :
    Answered i j t ∧ RequestDispatch.Protected i.layout m t := by
  rw [now] at expire
  obtain ⟨deadline,value,kept⟩ := deadline_change expire g
  have edit : Edit i.layout code (RequestDispatch.challenge i.layout j) m n :=
    fun a h _ miss => copy.stable _ h miss
  have changed := (edit.enlarge (challenge_within g.valid j)).trans
    ((mark.change g (by decide) (by decide)).trans deadline)
  have fixed (b : Nat) (fit : b < 152)
      (gap : b < 112 ∨ (125 ≤ b ∧ b < 128) ∨ 136 ≤ b) :
      t.read8 (cell i.layout j b) = i.mem.read8 (cell i.layout j b) := by
    have sub := record_inside g.valid j.isLt
    have before := table.inside (inside_table g.valid j.isLt)
    refine (kept b fit (by omega)).trans ((mark.keep g fit (by decide) (by omega)).trans
      ((copy.stable _ (RequestDispatch.cell_in g j fit) ?_).trans (before.octet b fit)))
    have addr := offset_nat sub.1 (off := 112) (n := 12) (by change 112+12 ≤ 152; decide) (by decide)
    have cnt : (record i.layout j.val).base.toNat + 152 ≤ 2^64 := sub.1
    change ¬(RequestDispatch.challenge i.layout j).Contains (cell i.layout j b)
    rw [Region.Contains,RequestDispatch.challenge,addr]
    unfold cell
    change ¬ (_ ≤ ((record i.layout j.val).base + BitVec.ofNat 64 b).toNat ∧ _ < _ + 12)
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨⟨⟨fun b hb => fixed b (by omega) (by omega),?_,?_,?_,seq.trans (changed.epoch g)⟩,
    ?_,value,fixed⟩,changed.protected g (inside_table g.valid j.isLt)⟩
  · intro b hb
    have eq := fixed (72+b) (by omega) (by omega)
    unfold cell at eq
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at eq
    exact eq
  · exact (kept 124 (by decide) (by decide)).trans mark.single
  · intro k ne
    exact (table.inside (inside_table g.valid k.isLt)).trans (changed.other g ne)
  · intro b hb
    have fit : b < 12 := by simpa using hb
    have stored := (copy.byte b fit).trans (source b hb)
    have stable := (kept (112+b) (by omega) (by omega)).trans
      (mark.keep g (by omega) (by decide) (by omega))
    unfold cell at stable
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at stable
    exact stable.trans stored

end Discv5.OnWhoareyou
