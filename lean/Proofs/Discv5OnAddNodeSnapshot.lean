import Proofs.Discv5OnAddNodeTable
import Proofs.Discv5OnAddNodePayload

namespace Discv5.OnAddNode
open Discv5.Baseline

structure Reader where
  byte : Bytes
  word : Address → Address
  node : Address → NodeAdd.NodeId
  little : ∀ a, word a = word64 (fun i => byte (a + BitVec.ofNat 64 i)) 0
  network : ∀ a i, i < 32 → NodeAdd.idBytes (node a) i = byte (a + BitVec.ofNat 64 i)

namespace Reader

def endpoint (m : Reader) (a : Address) : ENREndpoint.Endpoint :=
  ⟨m.word a,m.word (a+8#64),m.word (a+16#64),m.word (a+24#64)⟩

def slot (m : Reader) (a : Address) : NodeAdd.Slot :=
  ⟨m.node a,m.byte (a+104#64),m.byte (a+105#64),m.word (a+112#64),m.word (a+120#64),m.endpoint (a+72#64)⟩

def policy (m : Reader) (a : Address) : IPFits.Policy :=
  ⟨m.word (a+0x810#64),m.word (a+0x808#64),m.word (a+0x818#64),
   m.word (a+0x820#64),m.word (a+0x828#64) != 0⟩

def table (m : Reader) (work : Address) : NodeAdd.Table :=
  let a := m.word (work+8#64)
  let start := a+2096#64
  ⟨m.node (a+72#64),start,m.word (work+24#64),m.word (a+168#64),m.policy a,
    fun i => m.slot (Discv5.Reference.NodeCount.slotAddress start i)⟩

def Same (m n : Reader) (a : Address) (width : Nat) :=
  ∀ i < width, m.byte (a + BitVec.ofNat 64 i) = n.byte (a + BitVec.ofNat 64 i)

variable {m n : Reader} {a : Address} {width : Nat}

theorem Same.slice (same : m.Same n a width) (i k : Nat) (fit : i+k ≤ width) :
    m.Same n (a + BitVec.ofNat 64 i) k := by
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact same _ (by omega)

theorem Same.word (same : m.Same n a 8) : m.word a = n.word a := by
  rw [m.little,n.little]
  unfold word64
  simp only [Nat.zero_add,same 0 (by decide),same 1 (by decide),same 2 (by decide),same 3 (by decide),
    same 4 (by decide),same 5 (by decide),same 6 (by decide),same 7 (by decide)]

theorem Same.node (same : m.Same n a 32) : m.node a = n.node a := by
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  let i := 31 - bit/8
  have fit : i < 32 := by dsimp [i]; omega
  have offset : 8 * (31 - i) + bit % 8 = bit := by dsimp [i]; omega
  have lane := (m.network a i fit).trans ((same i fit).trans (n.network a i fit).symm)
  have eq := congrArg (fun b : BitVec 8 => b.getLsbD (bit % 8)) lane
  simpa only [NodeAdd.idBytes,BitVec.getLsbD_extractLsb',Nat.mod_lt bit (by decide : 0 < 8),
    decide_true,Bool.true_and,offset] using eq

theorem Same.endpoint (h : m.Same n a 32) : m.endpoint a = n.endpoint a := by
  have head : m.Same n a 8 := fun i hi => h i (by omega)
  unfold Reader.endpoint
  congr 1
  · exact head.word
  · exact (h.slice 8 8 (by decide)).word
  · exact (h.slice 16 8 (by decide)).word
  · exact (h.slice 24 8 (by decide)).word

theorem Same.slot (h : m.Same n a 448) : m.slot a = n.slot a := by
  have head : m.Same n a 32 := fun i hi => h i (by omega)
  unfold Reader.slot
  congr 1
  · exact head.node
  · exact h 104 (by decide)
  · exact h 105 (by decide)
  · exact (h.slice 112 8 (by decide)).word
  · exact (h.slice 120 8 (by decide)).word
  · exact (h.slice 72 32 (by decide)).endpoint

theorem Same.policy (h : m.Same n a 245392) : m.policy a = n.policy a := by
  have e810 : m.word (a+0x810#64) = n.word (a+0x810#64) := (h.slice 0x810 8 (by decide)).word
  have e808 : m.word (a+0x808#64) = n.word (a+0x808#64) := (h.slice 0x808 8 (by decide)).word
  have e818 : m.word (a+0x818#64) = n.word (a+0x818#64) := (h.slice 0x818 8 (by decide)).word
  have e820 : m.word (a+0x820#64) = n.word (a+0x820#64) := (h.slice 0x820 8 (by decide)).word
  have e828 : m.word (a+0x828#64) = n.word (a+0x828#64) := (h.slice 0x828 8 (by decide)).word
  rw [Reader.policy,Reader.policy,e810,e808,e818,e820,e828]

theorem preserved {l : Layout} (v : l.Valid)
    (eq : ∀ p, l.context.Contains p ∨ l.stateRegion.Contains p → m.byte p = n.byte p)
    (ptr : n.word (l.workspace.base + 8#64) = l.state) :
    m.word (l.workspace.base + 8#64) = l.state ∧ TableSame (m.table l.workspace.base) (n.table l.workspace.base) := by
  have agree {r : Region} (valid : r.Valid) (hit : ∀ a, r.Contains a → l.context.Contains a ∨ l.stateRegion.Contains a) :
      m.Same n r.base r.size := by
    intro i hi
    apply eq
    apply hit
    rw [Region.Contains,window_base valid hi]
    omega
  have work : m.Same n l.workspace.base 32 := agree (Layout.context_inside v).1 (fun _ => Or.inl)
  have st : m.Same n l.state 245392 := agree v.stateValid (fun _ => Or.inr)
  have start : m.word (l.workspace.base + 8#64) = l.state := (work.slice 8 8 (by decide)).word.trans ptr
  refine ⟨start,?_⟩
  unfold table
  rw [start,ptr]
  refine ⟨(st.slice 72 32 (by decide)).node,rfl,(work.slice 24 8 (by decide)).word,
    (st.slice 168 8 (by decide)).word,st.policy,?_⟩
  intro i hi
  change i < 442 at hi
  have tableBytes : m.Same n (l.state+2096#64) (442*448) := st.slice 2096 _ (by decide)
  exact (tableBytes.slice (448*i) 448 (by omega)).slot

end Reader
end Discv5.OnAddNode
