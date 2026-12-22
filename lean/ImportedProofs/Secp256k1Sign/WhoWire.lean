import ImportedProofs.Secp256k1Sign.WhoResponse
import ImportedProofs.Discv5Reply.Descriptor

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Discv5.Copy.ARM64 (readBytes)
open PacketEncode (SameBytes)
open RequestDispatch (Wire wireAt record)
open Crypto.HMACSHA256 (EncodedByteList)

set_option maxRecDepth 32000
set_option maxHeartbeats 2200000

variable {i : Input} {j : Nat} {m n : Memory}

structure MessageSource (i : Input) (j : Nat) (m : Memory) : Prop where
  slot : SameBytes i.mem m (record i.layout j)
  seq : SameBytes i.mem m (RequestDispatch.sequence i.layout)
  state : m.read64 (i.layout.scratch.base + 8) = i.layout.state

def Plaintext (i : Input) (j : Nat) (m : Memory) :=
  EncodedByteList m i.layout.plaintext.base
    ⟨1304,24,((wireAt i.mem i.layout j).packet i.send).plaintext⟩

theorem MessageSource.fields (src : MessageSource i j m) (valid : Input.Valid i)
    (active : waiting i = some j) :
    (wireAt m i.layout j).Valid ∧
    (wireAt m i.layout j).request = (wireAt i.mem i.layout j).request := by
  have old := valid.message j (waiting_bound active)
  have kind : (wireAt m i.layout j).kind = (wireAt i.mem i.layout j).kind :=
    src.slot.octet 125 (by change 125 < 152; decide)
  by_cases ping : (wireAt i.mem i.layout j).kind = 1
  · have id : (wireAt m i.layout j).id = (wireAt i.mem i.layout j).id :=
      src.slot.word 104 (by change 104 + 8 ≤ 152; decide)
    have seq : (wireAt m i.layout j).sequence = (wireAt i.mem i.layout j).sequence :=
      src.seq.first (Nat.le_refl 8)
    exact ⟨fun h => False.elim (h (kind.trans ping)), by
      simp only [Wire.request,RequestMessage.payload,id,kind,seq,ping,if_true]⟩
  · have count := old ping
    simp only [wireAt,RequestDispatch.readSlot,RequestDispatch.tableAt,List.length_map,List.length_range] at count
    rw [RequestDispatch.wire_same src.slot src.seq count]
    exact ⟨old,rfl⟩

theorem MessageSource.plaintext (src : MessageSource i j m) (valid : Input.Valid i)
    (active : waiting i = some j) {bytes : List (BitVec 8)}
    (enc : let w := wireAt m i.layout j
           RequestMessage.reference w.id w.kind w.sequence w.distances = .ok bytes)
    (data : readBytes n i.layout.plaintext.base bytes.length = bytes) :
    Plaintext i j n := by
  obtain ⟨ok,eq⟩ := src.fields valid active
  have content := Except.ok.inj (enc.symm.trans ((wireAt m i.layout j).encoded ok))
  rw [eq] at content
  exact Reply.descriptor ((wireAt i.mem i.layout j).assembled
    (valid.message j (waiting_bound active)) i.send) (data.trans content)

end Discv5.OnWhoareyou
