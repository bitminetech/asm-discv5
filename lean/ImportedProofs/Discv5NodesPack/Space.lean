import ImportedProofs.Discv5NodesPack.Chain
import ImportedProofs.Discv5NodesSend.Lease

namespace Discv5.NodesPack
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)

set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {m n : Memory}

open NodesSend (Request Record)

def level (l : Layout) := NodesSend.level l + BitVec.ofNat 64 (NodesSend.outer l).bytes

def outer (l : Layout) : Region :=
  ⟨level l + BitVec.ofNat 64 l.linkBytes,
    match l.isa with | .arm64 => 96 | .x86_64 => 80 | .riscv64 => 112⟩

def loan (l : Layout) (code : Address → Prop) (q : Address) :=
  code q ∨ (outer l).Contains q

def footprint (l : Layout) (code : Address → Prop) :=
  NodesSend.footprint l (loan l code)

def nested (l : Layout) (q : Address) :=
  (NodesSend.outer l).Contains q ∨ NodesSend.nested l q

structure Space (l : Layout) (code : Address → Prop) : Prop where
  reply : l.origin = .reply
  offset : l.messageOffset = 24
  top : l.sp.toNat + (Reply.upper l).bytes + (NodesSend.outer l).bytes +
    l.linkBytes + (outer l).bytes ≤ 2^64
  frame : ∀ q, (Reply.upper l).Contains q →
    ¬ l.stateArea.Contains q ∧ ¬ l.scratch.Contains q ∧ ¬ l.actions.Contains q
  text : ∀ q, NodesSend.loan l (loan l code) q → ¬ (Reply.upper l).Contains q ∧ ¬ privateArea l q
  separate : ∀ q, loan l code q → ¬ (NodesSend.outer l).Contains q
  outside : ∀ q, code q → ¬ (outer l).Contains q

variable {r : Request} {code : Address → Prop} {q : Address}

structure InputAt (l : Layout) (r : Request) (i : Input) (m : Memory) : Prop where
  data : Data m l i r
  valid : l.Valid i
  dest : i.destination = r.source

namespace Space
variable (g : Space l code)
include g

theorem level_nat : (level l).toNat =
    l.sp.toNat + (Reply.upper l).bytes + (NodesSend.outer l).bytes := by
  have hi := g.top
  have pos : 0 < (outer l).bytes := by unfold outer; cases l.isa <;> simp
  simp only [level,NodesSend.level,BitVec.toNat_add,BitVec.toNat_ofNat]
  omega

theorem valid : (outer l).Valid := by
  have hi := g.top
  have pos : 0 < (outer l).bytes := by unfold outer; cases l.isa <;> simp
  change (level l + BitVec.ofNat 64 l.linkBytes).toNat + (outer l).bytes ≤ 2^64
  rw [BitVec.toNat_add,g.level_nat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  exact hi

theorem child (d : InputAt l r i m) :
    NodesSend.Space l (prepare i (packet r)) (packet r) (loan l code) := by
  have hi := g.top
  have v := packet_valid d.data.ready
  exact ⟨v,d.dest,⟨prepared i v,g.reply,g.offset,valid_prepare d.valid g.offset v,
    by omega,g.frame,g.text⟩,by omega,g.separate⟩

theorem held (h : loan l code q) :
    footprint l code q ∧ ¬ nested l q ∧ ¬ Reply.Data l q := by
  obtain ⟨x,y⟩ := g.text _ (.inl h)
  exact ⟨.inl (.inl h),fun a => a.elim (g.separate _ h)
    (fun b => b.elim x (fun c => y (.inl c))),fun a => y (.inr a)⟩

theorem data (v : l.Valid i) (h : Reply.Data l q) :
    footprint l code q ∧ ¬ (outer l).Contains q ∧ ¬ nested l q := by
  refine ⟨.inr (.inr (.inr h)),fun a => (g.held (.inr a)).2.2 h,?_⟩
  rintro (c|u|s)
  · exact (g.text _ (.inr c)).2 (.inr h)
  · have t := g.frame q u
    exact h.elim t.1 (fun e => e.elim t.2.1 t.2.2)
  · exact h.elim (fun e => v.stackState q ⟨s,e⟩) (fun e => e.elim
      (fun a => v.stackScratch q ⟨s,a⟩) (fun a => v.stackActions q ⟨s,a⟩))

end Space

theorem InputAt.rest (d : InputAt l r i m) : InputAt l (NodesPack.rest r) i m :=
  ⟨d.data.rest,d.valid,d.dest⟩

theorem InputAt.send (d : InputAt l r i m) (g : Space l code)
    (out : Functional l (prepare i (packet r)) m n) (same : Stable l m n) :
    InputAt l r (after (prepare i (packet r))) n :=
  ⟨d.data.send d.valid g.reply g.offset out same,valid_after (g.child d).inner.valid out,d.dest⟩

theorem InputAt.lease (d : InputAt l r i m) {k : Nat} (h : k < r.records.length) :
    NodesSend.Lease l m r.records[k] :=
  ⟨d.data.source.records _ (List.getElem_mem _),d.data.before.state,
    d.data.ready.canonical _ (List.getElem_mem _)⟩

end Discv5.NodesPack
