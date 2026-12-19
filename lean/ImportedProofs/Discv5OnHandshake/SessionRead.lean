import ImportedProofs.Discv5OnHandshake.AddFrame
import ImportedProofs.Discv5OnMessagePacket.Arrival

namespace Discv5.OnHandshake
open Arm64 (Memory)
open SendMessage (Layout Within tableSlot SameSlot)
open OnMessagePacket (sessions_apart)
open PacketEncode (SameBytes Bytes)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open SessionPut (scalarByte payloadByte)

/-- Handler replies use the responder half of the shared secret. -/
def responder (i : Input) (k : SessionKeys) : SendMessage.Session :=
  ⟨⟨(payload i k).marker,bytes i.sender,bytes i.endpoint⟩,0,
    Vector.ofFn fun j => k.recipientKey[j.val]!⟩

def updated (d : SendMessage.Input) (i : Input) (k : SessionKeys) : SendMessage.Input :=
  {d with sessions := fun j => if j = selected i then responder i k else d.sessions j}

variable {l : Layout} {d : SendMessage.Input} {i : Input} {m n : Memory}
  {k : SessionKeys} {j : Nat}

theorem updated_valid (v : l.Valid d) (i : Input) (k : SessionKeys) : l.Valid (updated d i k) :=
  ⟨v.state,v.scratch,v.actions,v.room,v.scratchFits,v.queue,v.aligned,v.capacity,
    v.capacityFits,v.stateScratch,v.stateActions,v.scratchActions,v.stackState,v.stackScratch,
    v.stackActions,v.stackRoom,v.stackTop,v.stackAlign,v.message⟩

private theorem scalar_word (w : Word) (a : Word)
    (h : ∀ b < 8, m.read8 (a + BitVec.ofNat 64 b) = scalarByte w b) :
    m.read64 a = w := by
  have eq := OnAddNode.ARM64.load64 m a 0
  rw [BitVec.add_zero] at eq
  rw [eq,OnAddNode.word64]
  unfold OnAddNode.ARM64.atBase
  simp only [Nat.zero_add]
  rw [h 7 (by decide),
    h 6 (by decide),
    h 5 (by decide),
    h 4 (by decide),
    h 3 (by decide),
    h 2 (by decide),
    h 1 (by decide),
    h 0 (by decide)]
  have lane (b : Nat) : scalarByte w b = w.extractLsb' (8*b) 8 := by rfl
  simp only [lane,Nat.reduceMul,BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8),
    BitVec.extractLsb'_eq_self]

theorem Installed.marker (h : Installed l i k m n) :
    n.read64 ((chosenSlot l i).base+64) = (payload i k).marker := by
  apply scalar_word
  intro b hb
  have byte := h.content (64+b) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at byte
  simpa only [payloadByte,if_neg (by omega : ¬64+b < 32),if_neg (by omega : ¬64+b < 64),
    if_pos (by omega : 64+b < 72),Nat.add_sub_cancel_left] using byte

theorem Installed.counter (h : Installed l i k m n) :
    n.read64 ((chosenSlot l i).base+104) = 0 := by
  apply scalar_word
  intro b hb
  have byte := h.content (104+b) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc] at byte
  simpa only [payloadByte,if_neg (by omega : ¬104+b < 32),if_neg (by omega : ¬104+b < 64),
    if_neg (by omega : ¬104+b < 72),if_neg (by omega : ¬104+b < 88),
    if_neg (by omega : ¬104+b < 104),Nat.add_sub_cancel_left] using byte

theorem Installed.slot (h : Installed l i k m n) :
    SameSlot (tableSlot n (chosenSlot l i).base) (responder i k).slot := by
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

theorem Installed.key (h : Installed l i k m n) :
    Bytes n (l.writeKey (selected i)).base (responder i k).writeKey.toList := by
  intro b hb
  have bound : b < 16 := by simpa using hb
  have byte := h.content (72+b) (by omega)
  rw [BitVec.ofNat_add,← BitVec.add_assoc,payloadByte,if_neg (by omega : ¬72+b < 32),
    if_neg (by omega : ¬72+b < 64),if_neg (by omega : ¬72+b < 72),
    if_pos (by omega : 72+b < 88),Nat.add_sub_cancel_left] at byte
  simpa only [chosenSlot,Layout.slot,Layout.writeKey,Layout.atOffset,BitVec.ofNat_add,
    BitVec.add_assoc,responder,Vector.getElem_toList,Vector.getElem_ofFn,payload,SessionPut.inserted] using byte

end Discv5.OnHandshake
