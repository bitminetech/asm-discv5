import ImportedProofs.Secp256k1Sign.WhoCacheFrame
import ImportedProofs.Discv5RequestDispatch.Store

namespace Discv5.OnWhoareyou
open Arm64 (Memory)
open SendMessage (Layout Word Within tableSlot SameSlot Changes)
open PacketEncode (SameBytes Bytes)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionPut (scalarByte payloadByte)
open Crypto.ARM64.Imported (write64_byte read8_write64_outside_ne)

set_option maxHeartbeats 1500000
set_option maxRecDepth 27000

def initiator (i : Input) (k : SessionKeys) : SendMessage.Session :=
  ⟨⟨(installation i k).marker,i.send.idByte,i.send.endpointByte⟩,1,writeKey k⟩

structure Installed (i : Input) (k : SessionKeys) (m : Memory) : Prop where
  content : ∀ b < 112, m.read8 ((chosenSlot i).base + BitVec.ofNat 64 b) =
    payloadByte (installation i k) b

variable {i : Input} {m n t : Memory} {k : SessionKeys} {j : Nat}

private theorem scalar_word (w : Word) (a : Word)
    (h : ∀ b < 8, m.read8 (a + BitVec.ofNat 64 b) = scalarByte w b) :
    m.read64 a = w := by
  apply RequestDispatch.get_word
  intro b hb
  rw [h b hb,scalarByte]
  rfl

theorem counter_store (bytes : ∀ b < 112, m.read8 ((chosenSlot i).base + BitVec.ofNat 64 b) =
    payloadByte (payload i k) b) :
    Installed i k (m.write64 ((chosenSlot i).base + 104) 1) := by
  constructor
  intro b hb
  rw [installed]
  by_cases early : b < 104
  · rw [read8_write64_outside_ne _ _ _ _ ?_,bytes b hb]
    · unfold payloadByte
      simp only [early,if_true]
    · intro j eq
      have same := RecordBuild.Change.direct_unique (chosenSlot i).base b (by omega)
        (104+j.val) (by omega) (by simpa only [id,BitVec.ofNat_add,← BitVec.add_assoc] using eq)
      omega
  · let off : Fin 8 := ⟨b-104,by omega⟩
    have eq : b = 104 + off.val := by dsimp [off];omega
    rw [eq,BitVec.ofNat_add,← BitVec.add_assoc,payloadByte,
      if_neg (by omega : ¬104+off.val < 32),if_neg (by omega : ¬104+off.val < 64),
      if_neg (by omega : ¬104+off.val < 72),if_neg (by omega : ¬104+off.val < 88),
      if_neg (by omega : ¬104+off.val < 104),Nat.add_sub_cancel_left]
    exact write64_byte _ _ _ off

theorem Installed.marker (h : Installed i k n) :
    n.read64 ((chosenSlot i).base+64) = (installation i k).marker := by
  apply scalar_word
  intro b hb
  have byte := h.content (64+b) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at byte
  simpa only [payloadByte,if_neg (by omega : ¬64+b < 32),if_neg (by omega : ¬64+b < 64),
    if_pos (by omega : 64+b < 72),Nat.add_sub_cancel_left] using byte

theorem Installed.counter (h : Installed i k n) :
    n.read64 ((chosenSlot i).base+104) = 1 := by
  apply scalar_word
  intro b hb
  have byte := h.content (104+b) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at byte
  simpa only [payloadByte,if_neg (by omega : ¬104+b < 32),if_neg (by omega : ¬104+b < 64),
    if_neg (by omega : ¬104+b < 72),if_neg (by omega : ¬104+b < 88),
    if_neg (by omega : ¬104+b < 104),Nat.add_sub_cancel_left] using byte

theorem Installed.slot (h : Installed i k n) :
    SameSlot (tableSlot n (chosenSlot i).base) (initiator i k).slot := by
  refine ⟨h.marker,?_,?_⟩
  · intro b hb
    have byte := h.content b (by omega)
    rw [payloadByte,if_pos hb] at byte
    exact byte
  · intro b hb
    have byte := h.content (32+b) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc,payloadByte,if_neg (by omega : ¬32+b < 32),
      if_pos (by omega : 32+b < 64),Nat.add_sub_cancel_left] at byte
    exact byte

theorem Installed.key (h : Installed i k n) :
    Bytes n (i.layout.writeKey (selected i)).base (initiator i k).writeKey.toList := by
  intro b hb
  have bound : b < 16 := by simpa using hb
  have byte := h.content (72+b) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc,payloadByte,if_neg (by omega : ¬72+b < 32),
    if_neg (by omega : ¬72+b < 64),if_neg (by omega : ¬72+b < 72),
    if_pos (by omega : 72+b < 88),Nat.add_sub_cancel_left] at byte
  simpa only [chosenSlot,Layout.slot,Layout.writeKey,Layout.atOffset,BitVec.ofNat_add,
    BitVec.add_assoc,initiator,Vector.getElem_toList,Vector.getElem_ofFn,installation,writeKey,SessionPut.inserted] using byte


theorem Installed.kept (h : Installed i k m) (stable : SameBytes m n (chosenSlot i)) :
    Installed i k n :=
  ⟨fun b hb => (stable.octet b hb).trans (h.content b hb)⟩

theorem Installed.sessions (h : Installed i k n) (v : i.layout.Valid i.send) (init : i.Valid)
    (before : BeforePut i i.mem m)
    (frame : Changes (held i) m n (chosenSlot i).Contains)
    (sent : Option SendPacket.Send) (idx : Nat) (hi : idx < 256) :
    NodesPack.SlotValue i.layout n idx ((resendInput i k sent).sessions idx) := by
  change NodesPack.SlotValue i.layout n idx
    (if idx = selected i then initiator i k else i.send.sessions idx)
  by_cases chosen : idx = selected i
  · subst idx
    rw [if_pos rfl]
    exact ⟨h.slot,h.counter,h.key⟩
  rw [if_neg chosen]
  have sub := Layout.slot_inside v hi
  have whole := sub.trans (Layout.session_inside v)
  have apart := NodesPack.distinct_slots v hi
    (show selected i < 256 from SessionPut.selected_bound _ _ _) chosen
  have stable : SameBytes i.mem n (i.layout.slot idx) := by
    refine ⟨sub.1,?_⟩
    intro p hit
    have inside := whole.2 _ hit
    exact (frame _ (.inl inside) (fun bad => apart _ ⟨hit,bad⟩)).trans
      (before.state _ inside (fun bad => Layout.cursor_sessions v _ ⟨bad,sub.2 _ hit⟩))
  obtain ⟨slot,clock,key⟩ := init.core.slots idx hi
  exact ⟨SendMessage.slot_kept stable slot,
    (stable.word 104 (Nat.le_refl 112)).trans clock,
    (stable.inside (d := i.layout.writeKey idx) (Layout.slot_fields v hi).2.1).initial_bytes
      (by change (i.send.sessions idx).writeKey.toList.length ≤ 16; simp) key⟩

end Discv5.OnWhoareyou
