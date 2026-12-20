import Proofs.Discv5DeriveKeysRISCV64PublicInputs
import Proofs.Discv5DeriveKeysSupplierDisclosure
import Proofs.Discv5DeriveKeysRISCV64Supplier

/- The peer prefix follows asm-crypto Secp256k1ECDH.RISCVPair at the pin in platform/deps.sh.
   Discovery releases only the wrapper status. A rejected public peer never
   reaches the private scalar check, so its validity is not an input here. -/
namespace Crypto.Secp256k1.ECDH.RISCV64.Discv5Peer
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.Linked (Replay)
open Crypto.RISCV64.SailPort
open Crypto.X25519.Invert.RISCV64 (observations observations_append)
open Crypto.Secp256k1.PointMul.RISCV64 (saveCode save_public restore_public observations_length)
open Crypto.Baseline (CallAccess)
open Crypto.HMACSHA256.RISCV64 (within_scope)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 26000
set_option maxHeartbeats 7000000
attribute [local irreducible] LiftX.lift initialKey

structure PublicEntry (s t : CPU) : Prop where
  pc : s.pc = t.pc
  stack : s.reg 2#5 = t.reg 2#5
  link : s.reg 1#5 = t.reg 1#5
  peer : s.reg 10#5 = t.reg 10#5
  input : s.reg 11#5 = t.reg 11#5
  output : s.reg 12#5 = t.reg 12#5
  bytes : initialKey s = initialKey t

private theorem start_public {s t : CPU} (same : PublicEntry s t) :
    observations entryCode s = observations entryCode t := by
  have stackPc : (saved s).pc = (saved t).pc :=
    (save_effect s).pc.trans ((congrArg (· + 28#64) same.pc).trans (save_effect t).pc.symm)
  have tail : observations (pointPointers ++ [callLoad]) (saved s) =
      observations (pointPointers ++ [callLoad]) (saved t) :=
    fragment_public (off := 28) (by decide +kernel) stackPc (by change ([] : List Access) = []; rfl)
  rw [entryCode,List.append_assoc,observations_append,observations_append,save_public same.pc same.stack]
  exact congrArg (observations saveCode t ++ ·) tail

private theorem validated_pair {base : Addr} {s t : CPU} (cs : Initial base s) (ct : Initial base t)
    (ls : LiftRequirements base s) (lt : LiftRequirements base t) (same : PublicEntry s t) :
    ∃ x y events, Replay (imagesAt base) s events x ∧ Replay (imagesAt base) t events y ∧
      PeerResult base s x ∧ PeerResult base t y ∧ events.length ≤ LiftX.RISCV64.stepBound + 72 := by
  obtain ⟨x,events,left,obs,ru⟩ := ls.run_lift cs
  obtain ⟨y,other,right,obs2,rv⟩ := lt.run_lift ct
  have bound := lift_bound obs
  have eqTrace := lift_run_public ls lt cs ct same.stack same.peer same.bytes obs obs2
  subst other
  obtain ⟨px,rx,xpc⟩ := peer_run cs left ru
  obtain ⟨py,ry,ypc⟩ := peer_run ct right rv
  have branchTrace : observations peerGate x = observations peerGate y :=
    fragment_public (peer_checked 0) (xpc.trans ypc.symm) (by change ([] : List Access) = []; rfl)
  have eq : peerEvents s events x = peerEvents t events y := by
    unfold peerEvents
    rw [start_public same,branchTrace]
  rw [← eq] at py
  refine ⟨_,_,_,px,py,rx,ry,?_⟩
  simp only [peerEvents,List.length_append,observations_length]
  change 20 + events.length + 1 ≤ LiftX.RISCV64.stepBound + 72
  omega

theorem peer_paths {base : Addr} {s t : CPU} (cs : Initial base s) (ct : Initial base t)
    (ls : LiftRequirements base s) (lt : LiftRequirements base t) (same : PublicEntry s t)
    (allowed : (basePoint (initialKey s)).isSome = true → valid (inputValue s) = valid (inputValue t))
    (paddingS : ∀ r : PointAffine.RISCV64.PowerImage,
      s.mem.canExec (codeRegion base (.affine (.leaf r))).base (codeRegion base (.affine (.leaf r))).bytes = true)
    (paddingT : ∀ r : PointAffine.RISCV64.PowerImage,
      t.mem.canExec (codeRegion base (.affine (.leaf r))).base (codeRegion base (.affine (.leaf r))).bytes = true) :
    ∃ a b trace, Replay (imagesAt base) s trace a ∧ Replay (imagesAt base) t trace b ∧
      a.pc = s.reg 1#5 ∧ b.pc = t.reg 1#5 := by
  obtain ⟨x,y,events,left,right,rx,ry,bound⟩ := validated_pair cs ct ls lt same
  have hx := rx.value
  have hy := ry.value
  cases peer : basePoint (initialKey s) with
  | none =>
    have pt := (congrArg basePoint same.bytes).symm.trans peer
    obtain ⟨la,ra⟩ := peer_rejected cs left rx peer
    obtain ⟨lb,rb⟩ := peer_rejected ct right ry pt
    rw [peer] at hx
    rw [pt] at hy
    have eq := restore_public (hx.1.trans hy.1.symm)
      (rx.sp.trans ((congrArg (· - 400#64) same.stack).trans ry.sp.symm))
    rw [← eq] at lb
    exact ⟨_,_,_,la,lb,ra.pc,rb.pc⟩
  | some q =>
    have pt := (congrArg basePoint same.bytes).symm.trans peer
    rw [peer] at hx
    rw [pt] at hy
    have ke := key_public (hx.1.trans hy.1.symm) (rx.input.trans (same.input.trans ry.input.symm))
    letI : Prefix s := completePrefix s x events q
    letI : Prefix t := completePrefix t y events q
    have a : Invocation base s := peer_accepted cs left rx bound peer
    have b : Invocation base t := peer_accepted ct right ry bound pt
    have acceptance := allowed (by rw [peer];rfl)
    have pub : SamePublic s t := ⟨⟨same.pc,same.stack,same.link,same.peer,same.input,same.output,same.bytes,acceptance⟩,congrArg (events ++ ·) ke⟩
    cases decision : valid (inputValue s) with
    | true =>
      obtain ⟨_,_,trace,pa,pb,ra,rb⟩ := accepted_pair a b pub decision paddingS paddingT
      exact ⟨_,_,trace,pa,pb,ra.pc,rb.pc⟩
    | false =>
      obtain ⟨pa,ra⟩ := rejected_replay a decision
      obtain ⟨pb,rb⟩ := rejected_replay b (acceptance.symm.trans decision)
      have tr := rejection_public a b pub decision
      have sameB : Replay (imagesAt base) t (rejectedEvents s) (rejected t) := tr.symm ▸ pb
      exact ⟨_,_,rejectedEvents s,pa,sameB,ra.pc,rb.pc⟩

private theorem realize {base : Addr} (c : SailCall base) (env : ContractEnvironment c)
    {body : CPU} {events : List (List Access)} (path : Replay (imagesAt base) c.cpu events body) :
    ∃ actual, SailExecution env events actual ∧ BorrowAgreement (scope base c.cpu).protected body actual ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a) := by
  have borrowed := path.borrowed_accesses c.permissions
  have held (r : Image) (j : Nat) (fit : j < byteLength ((imagesAt base).bytes r) + 2) :
      (scope base c.cpu).protected ((imagesAt base).address r + BitVec.ofNat 64 j) :=
    .inl (.inr (.inr (.inr ⟨r, caller_region_contains_offset (codeRegion base r) (c.invocation.codeExtent r) j fit⟩)))
  obtain ⟨actual, scheduled, agreement⟩ := path.scheduled env.schedule 0
    (BorrowAgreement.refl _ _) (fun e he a ha => within_scope (borrowed e he a ha))
    (fun r j fit => held r j (by omega))
  obtain ⟨machine, ran, agrees, system⟩ := scheduled_transfer_preserves_system scheduled c.invocation.loaded
    c.placement held env.ram borrowed env.board env.initial
  exact ⟨actual, ⟨machine, ran, agrees, system⟩, agreement, borrowed⟩

theorem scheduled_pair {base : BitVec 64} (c d : SailCall base)
    (envC : ContractEnvironment c) (envD : ContractEnvironment d)
    (same : PublicEntry c.cpu d.cpu)
    (allowed : (basePoint (initialKey c.cpu)).isSome = true →
      valid (inputValue c.cpu) = valid (inputValue d.cpu)) :
    ∃ u v events cost, specification.costed c envC () events u cost ∧
      specification.costed d envD () events v cost := by
  obtain ⟨_,_,events,a,b,_,_⟩ := peer_paths c.invocation d.invocation c.loader d.loader same allowed
    (fun r => (c.placement (.affine (.leaf r))).executable)
    (fun r => (d.placement (.affine (.leaf r))).executable)
  obtain ⟨actC,runC,_,_⟩ := realize c envC a
  obtain ⟨actD,runD,_,_⟩ := realize d envD b
  exact ⟨actC,actD,events,events.length,⟨runC,rfl⟩,⟨runD,rfl⟩⟩

end Crypto.Secp256k1.ECDH.RISCV64.Discv5Peer

namespace Discv5.DeriveKeys.Supplier.RISCV64
open Crypto.Secp256k1.ECDH.RISCV64
open Discv5.DeriveKeys.RISCV64

theorem entered_pair {base : BitVec 64} {layout : LinkLayout} {s t}
    (c d : SailCall base) (envC : ContractEnvironment c) (envD : ContractEnvironment d)
    (left : AtECDH layout s c.cpu) (right : AtECDH layout t d.cpu)
    (ls : Layout s) (lt : Layout t)
    (h : Public s t) :
    ∃ u v events cost, specification.costed c envC () events u cost ∧
      specification.costed d envD () events v cost := by
  obtain ⟨pk,sk⟩ := arguments left ls
  obtain ⟨pk2,tk⟩ := arguments right lt
  have publicEntry : Discv5Peer.PublicEntry c.cpu d.cpu := by
    constructor
    · rw [left.pc,right.pc,h.pc]
    · change c.cpu.reg 2 = d.cpu.reg 2
      rw [left.stack,right.stack,h.frame]
    · change c.cpu.reg 1 = d.cpu.reg 1
      rw [left.link,right.link,h.pc]
    · change c.cpu.reg 10 = d.cpu.reg 10
      rw [left.publicKey,right.publicKey,h.pointers]
    · change c.cpu.reg 11 = d.cpu.reg 11
      rw [left.privateKey,right.privateKey,h.pointers]
    · change c.cpu.reg 12 = d.cpu.reg 12
      rw [left.out,right.out,h.workspace]
    · exact pk.trans (h.disclosure.peer.trans pk2.symm)
  apply Discv5Peer.scheduled_pair _ _ _ _ publicEntry
  rw [pk,sk,tk]
  exact after_peer h.disclosure

end Discv5.DeriveKeys.Supplier.RISCV64
