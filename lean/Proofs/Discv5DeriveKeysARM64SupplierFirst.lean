import Proofs.Discv5DeriveKeysARM64PeerTrace
import Proofs.Discv5DeriveKeysARM64FirstTrace

namespace Discv5.DeriveKeys.Supplier.ARM64
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation caller_region_contains_offset)
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Secp256k1.ECDH.ARM64
open Discv5.DeriveKeys.ARM64 (LinkLayout AtECDH Layout Public FetchedTrace linked_trace)
set_option maxRecDepth 32000
set_option maxHeartbeats 3600000
attribute [local irreducible] initialKey expected

private def text (p : Arm64.Program) : Region := ⟨p.base, p.code.length⟩

private theorem fetch_inside {prog : Arm64.Program} {pc : BitVec 64} {op : Arm64.Instr}
    (valid : (text prog).Valid) (fetched : prog.fetch pc = some op) : (text prog).Contains pc := by
  let off := (pc - prog.base).toNat
  have inside : off < prog.code.length := by
    by_contra outside
    have dropped : prog.code.drop off = [] := List.drop_eq_nil_of_le (Nat.le_of_not_gt outside)
    unfold Arm64.Program.fetch Arm64.Program.readWordOff at fetched
    change (if (prog.externAt? pc).isSome then none else
      (if off % 4 ≠ 0 then none else match prog.code.drop off with
        | b0 :: b1 :: b2 :: b3 :: _ => some (b3 ++ b2 ++ b1 ++ b0)
        | _ => none).bind Arm64.decode) = some op at fetched
    rw [dropped] at fetched
    split at fetched
    · contradiction
    · split at fetched <;> contradiction
  have restore : (text prog).base + BitVec.ofNat 64 off = pc := by
    change prog.base + BitVec.ofNat 64 (pc - prog.base).toNat = pc
    rw [BitVec.ofNat_toNat]
    bv_omega
  rw [← restore]
  exact caller_region_contains_offset _ valid off inside

structure Boundary (base continuation : BitVec 64) : Prop where
  valid : ∀ i, (codeRegion base i).Valid
  away : ∀ i, ¬ (codeRegion base i).Contains continuation

theorem Boundary.first {base continuation : BitVec 64} {s t : Arm64.State}
    {events : List InstructionObservation} (run : LinkedExecution (imagesAt base) s events t)
    (bound : Boundary base continuation) :
    ∀ e ∈ events, e.pc ≠ continuation := by
  induction run with
  | nil => simp
  | @step before _ _ i _ _ _ site _ _ ih =>
    intro e member
    rcases List.mem_cons.mp member with rfl | tail
    · intro hit
      change before.pc = continuation at hit
      exact bound.away i (hit ▸ fetch_inside (bound.valid i) site)
    · exact ih _ tail

variable {base : BitVec 64} {s t one two u v : State}
  {xs ys : List InstructionObservation}

theorem Boundary.unique (layout : LinkLayout)
    (bound : Boundary base (s.readReg64 .lr))
    (left : LinkedExecution (imagesAt base) s xs u) (first : u.pc = s.readReg64 .lr)
    (right : LinkedExecution (imagesAt base) s ys v) (second : v.pc = s.readReg64 .lr) :
    xs = ys ∧ u = v := by
  exact FetchedTrace.firstReturn_trace_unique (base := base) (layout := layout)
    (linked_trace left) first (bound.first left) (linked_trace right) second (bound.first right)

/-- Each of the two actual traces is the unique prefix ending at the
    caller's continuation. A shared prefix stopping before RET cannot serve
    as a witness. -/
theorem paired_returns {layout : LinkLayout}
    (a : Nested base one) (b : Nested base two)
    (l : Boundary base (one.readReg64 .lr)) (r : Boundary base (two.readReg64 .lr))
    (left : AtECDH layout s one) (right : AtECDH layout t two)
    (ls : Layout s) (lt : Layout t) (h : Public s t)
    (runA : LinkedExecution (imagesAt base) one xs u) (outA : Returned one u)
    (runB : LinkedExecution (imagesAt base) two ys v) (outB : Returned two v) :
    xs = ys := by
  obtain ⟨pk,sk⟩ := arguments left ls
  obtain ⟨pk2,tk⟩ := arguments right lt
  have publicEntry : Discv5Peer.PublicEntry one two := by
    constructor
    · rw [left.pc,right.pc,h.pc]
    · rw [left.stack,right.stack,h.frame]
    · rw [left.publicKey,right.publicKey,h.pointers]
    · rw [left.privateKey,right.privateKey,h.pointers]
    · rw [left.out,right.out,h.workspace]
    · rw [left.link,right.link,h.pc]
    · exact pk.trans (h.disclosure.peer.trans pk2.symm)
  obtain ⟨_,_,_,first,second,hx,hy⟩ := Discv5Peer.peer_paths a.entry b.entry a.placement
    b.placement a.loader b.loader a.literals b.literals publicEntry (by
      rw [pk,sk,tk]
      exact after_peer h.disclosure)
  exact (l.unique layout runA outA.pc first hx).1.trans (r.unique layout second hy runB outB.pc).1

end Discv5.DeriveKeys.Supplier.ARM64
