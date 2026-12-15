import Proofs.Discv5OnAddNodeSnapshot
import Proofs.Discv5OnAddNodeReturn

namespace Discv5.OnAddNode
open Discv5.Baseline

theorem protected_inputs {l : Layout} (v : l.Valid) {a : Address}
    (hit : l.context.Contains a ∨ l.stateRegion.Contains a) :
    ¬l.record.Contains a ∧ ¬l.decoder.Contains a ∧ ¬l.output.Contains a ∧ ¬l.stack.Contains a := by
  obtain ⟨o,r,d,_⟩ := Layout.workspace_separation v
  rcases hit with c|st
  · exact ⟨r a c,d a c,o a c,v.workspaceStack a ((Layout.context_inside v).2 a c)⟩
  · have w := opposite v.workspaceState a st
    exact ⟨fun x => w ((Layout.record_inside v).2 a x),fun x => w ((Layout.decoder_inside v).2 a x),
      fun x => w ((Layout.output_inside v).2 a x),v.stateStack a st⟩

theorem Published.preserve {r : ENRDecode.CheckedRecord} {m n : Octets}
    (pub : Published m r) (size : r.publicKey.size = 33) (eq : ∀ i < 128, n i = m i) : Published n r := by
  have copy {base : Nat} {data : List UInt8} (src : Slice m base data) (fit : base + data.length ≤ 128) :
      Slice n base data := fun i hi => (eq _ (by omega)).trans (src i hi)
  have le (x : Nat) : (ENRDecode.littleEndian 8 x).length = 8 := by simp [ENRDecode.littleEndian]
  have addr {k room : Nat} (x : Option (Vector UInt8 k)) (fit : k ≤ room) :
      (ENRDecode.addressField room x).length = room := by
    cases x <;> simp [ENRDecode.addressField] <;> omega
  refine ⟨copy pub.id (by simp),copy pub.key ?_,copy pub.reserved (by simp),
    copy pub.sequence (by rw [le]; decide),copy pub.ip4 (by rw [addr _ (by decide)]; decide),
    copy pub.udp4 (by rw [le]; decide),copy pub.ip6 (by rw [addr _ (by decide)]; decide),
    copy pub.udp6 (by rw [le]; decide),copy pub.flags (by rw [le]; decide)⟩
  have len : r.publicKey.data.toList.length = 33 := size
  rw [len]
  decide

end Discv5.OnAddNode
