import Proofs.Discv5DeriveKeysX86_64Public
import Proofs.Discv5DeriveKeysSupplierDisclosure
import Proofs.Discv5DeriveKeysX86_64Supplier

/- The peer prefix follows asm-crypto Secp256k1ECDH.X86Pair at the pin in platform/deps.sh.
   Discovery releases only the wrapper status. A rejected public peer never
   reaches the private scalar check, so its validity is not an input here. -/
namespace Crypto.Secp256k1.ECDH.X86_64.Discv5Peer
open X86 Crypto.Baseline
open Crypto.Secp256k1.PublicKey (valid)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 26000
set_option maxHeartbeats 7000000
attribute [local irreducible] LiftX.lift initialKey

structure PublicEntry (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  peer : s.regs.get .rdi = t.regs.get .rdi
  input : s.regs.get .rsi = t.regs.get .rsi
  output : s.regs.get .rdx = t.regs.get .rdx
  bytes : initialKey s = initialKey t

private theorem validated_pair {base : Val} (cs ct : Call base) (same : PublicEntry cs.cpu ct.cpu) :
    ∃ x y events, LinkedReplay (family base) cs.authority cs.cpu events x ∧
    LinkedReplay (family base) ct.authority ct.cpu events y ∧
    PeerResult base cs.cpu x ∧ PeerResult base ct.cpu y ∧ events.length ≤ LiftX.X86_64.stepBound + 24 := by
  obtain ⟨u,events,left,obs,ru⟩ := cs.loader.run_lift cs.entry cs.placement
  obtain ⟨v,other,right,obs2,rv⟩ := ct.loader.run_lift ct.entry ct.placement
  have bound := lift_bound obs
  have eqTrace := lift_run_public cs.loader ct.loader cs.entry ct.entry cs.placement ct.placement
    same.stack same.peer same.bytes obs obs2
  subst other
  obtain ⟨px,rx,xpc⟩ := peer_run cs.entry cs.placement left ru
  obtain ⟨py,ry,ypc⟩ := peer_run ct.entry ct.placement right rv
  have eq : peerEvents cs.cpu events u = peerEvents ct.cpu events v := by
    unfold peerEvents
    rw [start_public cs.entry ct.entry same.stack,peer_gate_public (xpc.trans ypc.symm) ru.live rv.live]
  rw [← eq] at py
  refine ⟨_,_,_,px,py,rx,ry,?_⟩
  simp only [peerEvents,startEvents,List.length_append,parent_trace_length,List.length_singleton]
  change 12 + 1 + events.length + 2 ≤ LiftX.X86_64.stepBound + 24
  omega

private theorem peer_paths {base : Val} (cs ct : Call base) (same : PublicEntry cs.cpu ct.cpu)
    (allowed : (basePoint (initialKey cs.cpu)).isSome = true → valid (inputValue cs.cpu) = valid (inputValue ct.cpu)) :
    ∃ x y events, LinkedReplay (family base) cs.authority cs.cpu events x ∧
      LinkedReplay (family base) ct.authority ct.cpu events y := by
  cases peer : basePoint (initialKey cs.cpu) with
  | none =>
    obtain ⟨x,y,events,left,right,rx,ry,_⟩ := validated_pair cs ct same
    have hx := rx.value
    have hy := ry.value
    have pt := (congrArg basePoint same.bytes).symm.trans peer
    obtain ⟨la,_⟩ := peer_rejected cs.entry left rx peer
    obtain ⟨lb,_⟩ := peer_rejected ct.entry right ry pt
    rw [peer] at hx
    rw [pt] at hy
    have eq := restore_public (hx.1.trans hy.1.symm)
      (rx.stack.trans ((congrArg (· - 344#64) same.stack).trans ry.stack.symm)) rx.live ry.live
    rw [← eq] at lb
    exact ⟨_,_,_,la,lb⟩
  | some q =>
    exact paired cs ct
      ⟨same.stack,same.peer,same.input,same.output,same.bytes,allowed (by rw [peer]; rfl)⟩

private theorem code_held {base : Val} (c : Call base) (i : Image) (j : Nat)
    (inside : j < byteLength ((family base).bytes i)) :
    (borrowScope base c.cpu).protected ((family base).address i + BitVec.ofNat 64 j) :=
  .inl (.inl ⟨i, caller_region_contains_offset _ (c.codeValid i) j inside⟩)

theorem scheduled_pair {base : BitVec 64} (a b : Call base)
    (envA : Call.Environment a) (envB : Call.Environment b)
    (same : PublicEntry a.cpu b.cpu)
    (allowed : (basePoint (initialKey a.cpu)).isSome = true →
      valid (inputValue a.cpu) = valid (inputValue b.cpu)) :
    ∃ u v events cost, specification.costed a envA () events u cost ∧
      specification.costed b envB () events v cost := by
  obtain ⟨_,_,events,pathA,pathB⟩ := peer_paths a b same allowed
  obtain ⟨memA, runA, _⟩ := pathA.scheduled envA a.permissions (code_held a) 0 a.cpu.mem (KeepsBorrowed.refl _ _)
  obtain ⟨memB, runB, _⟩ := pathB.scheduled envB b.permissions (code_held b) 0 b.cpu.mem (KeepsBorrowed.refl _ _)
  exact ⟨_, _, events, events.length, ⟨by simpa using runA, rfl⟩, ⟨by simpa using runB, rfl⟩⟩

end Crypto.Secp256k1.ECDH.X86_64.Discv5Peer

namespace Discv5.DeriveKeys.Supplier.X86_64
open Crypto.Secp256k1.ECDH.X86_64
open Discv5.DeriveKeys.X86_64

theorem entered_pair {base : BitVec 64} {layout : LinkLayout} {s t}
    (a b : Call base) (envA : Call.Environment a) (envB : Call.Environment b)
    (left : AtECDH layout s a.cpu) (right : AtECDH layout t b.cpu)
    (ls : Layout s) (lt : Layout t)
    (h : Public s t) :
    ∃ u v events cost, specification.costed a envA () events u cost ∧
      specification.costed b envB () events v cost := by
  obtain ⟨pk,sk⟩ := arguments left ls
  obtain ⟨pk2,tk⟩ := arguments right lt
  have publicEntry : Discv5Peer.PublicEntry a.cpu b.cpu := by
    constructor
    · rw [left.stack,right.stack,h.frame]
    · rw [left.publicKey,right.publicKey,h.pointers]
    · rw [left.privateKey,right.privateKey,h.pointers]
    · rw [left.out,right.out,h.workspace]
    · exact pk.trans (h.disclosure.peer.trans pk2.symm)
  apply Discv5Peer.scheduled_pair _ _ _ _ publicEntry
  rw [pk,sk,tk]
  exact after_peer h.disclosure

end Discv5.DeriveKeys.Supplier.X86_64
