import ImportedProofs.Discv5RequestEnd.Permissions
import ImportedProofs.Discv5RequestEnd.X86_64Cost
namespace Discv5.RequestEnd.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

open LookupStart (privateByte Compatible)
open SendMessage (Every Covers)

def localByte (l : Layout) (q : Address) :=
  (own l).Contains q ∨ (LookupAdvance.outer l).Contains q ∨ l.scratch.Contains q ∨ l.stateArea.Contains q
def Operand (l : Layout) : Option (Address × Nat) → Prop
  | none => True
  | some (q,n) => ∀ j < n, localByte l (q + BitVec.ofNat 64 j)

theorem Operand.inside {op} (h : Operand l op) : Covers (localByte l) op := by
  intro q n eq
  rw [eq] at h
  exact h

structure Authorized (l : Layout) (code : Address → Prop) (e : Access) : Prop where
  fetch : ∀ n < e.length, code (e.pc + BitVec.ofNat 64 n)
  read : Operand l e.read
  write : Operand l e.write

theorem authorize (o : Start l i book d code initial) (k : Site) {e : Access}
    (pc : e.pc = sitePC initial.rip k)
    (size : offsets[k.val]! + e.length ≤ 232)
    (reads : Operand l e.read) (writes : Operand l e.write) : Authorized l (callerCode initial).Contains e := by
  refine ⟨?_,reads,writes⟩
  intro n fit
  rw [pc,sitePC,BitVec.add_assoc,← BitVec.ofNat_add]
  apply Discv5.Bucket.X86_64.offset_in o.entry.codeValid
  change offsets[k.val]!+n < 232
  omega

theorem frame_access (o : Start l i book d code initial) (off w : Nat) (fit : off+w ≤ 64) :
    Operand l (some ((stack initial).base + BitVec.ofNat 64 off,w)) := by
  intro j hj
  apply Or.inl
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have ok := o.envelope.valid
  rw [o.parent] at ok ⊢
  exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok _ (by change off+j < 64; omega)

theorem spill_access (o : Start l i book d code initial) (n : Nat) (fit : n ≤ 48) :
    Operand l (some (initial.regs.rsp - BitVec.ofNat 64 n,8)) := by
  have eq : (stack initial).base + BitVec.ofNat 64 (56-n) =
      initial.regs.rsp - BitVec.ofNat 64 n := by
    change initial.regs.rsp - 56#64 + _ = _
    have split : 56#64 = BitVec.ofNat 64 n + BitVec.ofNat 64 (56-n) := by
      rw [← BitVec.ofNat_add,show n+(56-n) = 56 by omega]
    rw [split,← BitVec.sub_sub,BitVec.sub_add_cancel]
  rw [← eq]
  exact frame_access o _ _ (by omega)

theorem link_read (o : Start l i book d code initial) : Operand l (some (initial.regs.rsp,8)) := by
  have h := spill_access o 0 (by decide)
  change Operand l (some (initial.regs.rsp - 0#64,8)) at h
  rw [BitVec.sub_zero] at h
  exact h

theorem call_access (o : Start l i book d code initial) :
    Operand l (some (top l-8#64,8)) := by
  intro k hk
  right; left
  have sub := o.envelope.link_inside o.arch
  exact sub.2 _ (mem_byte sub.1 hk)

theorem work_access (o : Start l i book d code initial) (off : Nat) (fit : off+8 ≤ 32) :
    Operand l (some (l.scratch.base+BitVec.ofNat 64 off,8)) := by
  intro k hk
  right; right; left
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have room := o.space.valid.room
  exact mem_byte o.space.valid.scratch.1 (by omega)

theorem lookup_access (o : Start l i book d code initial) (j : Fin 4) :
    Operand l (some ((lookupArea l j).base+32,8)) := by
  intro r hr
  right; right; right
  change l.stateArea.Contains ((lookupArea l j).base + BitVec.ofNat 64 32 + _)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have sub := lookup_inside o.space.valid j
  exact sub.2 _ (mem_byte sub.1 (by change 32+r < 1848; omega))

theorem state_access {size : Nat}
    (area : SendMessage.Within (⟨q,size⟩ : Crypto.Baseline.Region) l.stateArea) :
    Operand l (some (q,size)) :=
  fun _ fit => .inr (.inr (.inr (area.2 _ (mem_byte area.1 fit))))

theorem request_access (o : Start l i book d code initial) (off : Nat) (small : off+1 ≤ 152) :
    Operand l (some (i.request+BitVec.ofNat 64 off,1)) := by
  obtain ⟨r,data⟩ := o.before
  have area := record_inside o.space.valid r.isLt
  rw [data.layout.req]
  exact state_access ((SendMessage.offset_within (off := off) (n := 1) area.1 small (by decide)).trans area)

theorem peer_access (o : Start l i book d code initial) (small : n < NodeFind.slotCount)
    (off size : Nat) (fit : off+size ≤ 448) (pos : 0 < size) :
    Operand l (some (peerBase i n+BitVec.ofNat 64 off,size)) := by
  obtain ⟨r,data⟩ := o.before
  exact state_access (o.node_cell data.layout.nodes small fit pos)

theorem answer_access (o : Start l i book d code initial) (within : InRange i (.body (.respond n))) :
    Operand l (some (Reference.CandidateFind.slotAddress i.lookupBase n + 104,8)) := by
  obtain ⟨r,data⟩ := o.before
  obtain ⟨purpose,active,hit⟩ := within
  let j : Fin 16 := ⟨n,candidate_fit (data.layout.valid purpose active) hit⟩
  have sub := lookup_inside o.space.valid i.lookup.lookup
  have address : (LookupAdvance.candidateArea l i.lookup.lookup j).base =
      Reference.CandidateFind.slotAddress i.lookupBase n := by
    rw [LookupAdvance.candidate_address,data.layout.lookup]
  rw [← address]
  apply state_access
  rw [← LookupAdvance.flag_base]
  exact (LookupAdvance.flag_in j sub.1).trans sub

end Discv5.RequestEnd.X86_64
