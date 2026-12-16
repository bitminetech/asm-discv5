import ImportedProofs.Discv5PacketEncode.RISCV64CipherScope
import ImportedProofs.Discv5PacketEncode.RISCV64CipherEnd

namespace Discv5.PacketEncode.RISCV64

open Crypto.Baseline (Address BorrowScope CallAccess DataRace borrow_accesses_race_free)
open Crypto.HMACSHA256 (EncodedByteList)
open EthLibPacket.Networking.Discv5

set_option maxRecDepth 25000
set_option maxHeartbeats 2600000

abbrev Peer (scope : BorrowScope) := Crypto.AES128CTR.RISCV64.CtrEnvironment scope

variable {outer inner : BorrowScope}

/-- Start the callee at the actual position in the caller's schedule. -/
def childPeer (peer : Peer outer) (tick : Nat) (loan : Delegation outer inner) :
    Peer inner where
  schedule := {
    advance := fun j s => peer.schedule.advance (tick+j) s
    preserves := fun j s p hp => peer.schedule.preserves (tick+j) s p (loan.read p hp)
  }
  event j s := peer.event (tick+j) s
  permitted j s := loan.peer (peer.permitted (tick+j) s)

variable {l : Layout} {i : Input} {a : Authdata} {f : Discv5.PacketEncode.Frame}
    {image : Address → Prop} {base link : Address}

section
open Crypto.AES128CTR.RISCV64

theorem mask_delegation (call : WrapperInvocation base)
    (site : MaskSite l f link call.cpu) (w : Workspace l f i image)
    (arch : f.isa = .riscv64) (loaded : ∀ p, maskImage base p → image p)
    (input : call.inputExtent = 520) (extent : call.outputExtent = 520) :
    Delegation (packetScope l f image) call.scope := by
  rw [WrapperInvocation.scope,input,extent]
  exact (mask_scope site w arch loaded).1

theorem mask_scheduled (call : WrapperInvocation base)
    (site : MaskSite l f link call.cpu) (w : Workspace l f i image)
    (arch : f.isa = .riscv64) (loaded : ∀ p, maskImage base p → image p)
    (input : call.inputExtent = 520) (extent : call.outputExtent = 520)
    (args : MaskArguments call i a) (sizes : Buffers l i a)
    (peer : Peer (packetScope l f image)) (tick : Nat) :
    let loan := mask_delegation call site w arch loaded input extent
    let env := childPeer peer tick loan
    ∃ (out : Crypto.RISCV64.CPU) (events : List wrapperSpecification.Event),
      wrapperSpecification.scheduled call env events out ∧ events.length ≤ wrapperSpecification.stepBound call ∧
      wrapperSpecification.result call out ∧
      (∀ event ∈ events, ∀ access ∈ wrapperSpecification.accesses event,
        CallAccess (packetScope l f image) access ∧
          ∀ j state, ¬DataRace access (peer.event j state)) ∧
      CipherReturn (packetScope l f image).protected f.ctr f.masked call.cpu out ∧
      EncodedByteList out.mem f.masked.base (maskList i a) := by
  let loan := mask_delegation call site w arch loaded input extent
  let env := childPeer peer tick loan
  obtain ⟨out,events,run,bound,result,access,post,data⟩ :=
    mask_return call env args sizes w.stack arch site.stack site.arg3 extent
      (packetScope l f image).protected
      (fun j t p hp => (peer.schedule.preserves (tick+j) t p hp).symm)
  refine ⟨out,events,run,bound,result,?_,post,data⟩
  intro e he acc hacc
  have grant := loan.access (access e he acc hacc)
  exact ⟨grant,fun j state => borrow_accesses_race_free _ _ _ grant (peer.permitted j state)⟩

end

section
open Crypto.AES128GCMAE.RISCV64

def sealPeer (call : Invocation base) (peer : Peer outer) (tick : Nat)
    (loan : Delegation outer call.scope) : Environment call where
  schedule := (childPeer peer tick loan).schedule
  event j s := peer.event (tick+j) s.2
  allowed j s := loan.peer (peer.permitted (tick+j) s.2)

theorem seal_delegation (call : Invocation base)
    (site : SealSite l f link call.cpu) (w : Workspace l f i image)
    (arch : f.isa = .riscv64) (loaded : ∀ p, sealImage base p → image p)
    (input : call.inputExtent = l.message.bytes) (aad : call.aadExtent = 536) (extent : call.outputExtent = 1304) :
    Delegation (packetScope l f image) call.scope := by
  rw [Invocation.scope,input,aad,extent]
  exact (seal_scope site w arch loaded).1

theorem seal_scheduled (call : Invocation base)
    (site : SealSite l f link call.cpu) (w : Workspace l f i image)
    (arch : f.isa = .riscv64) (loaded : ∀ p, sealImage base p → image p)
    (input : call.inputExtent = l.message.bytes) (aad : call.aadExtent = 536) (extent : call.outputExtent = 1304)
    (args : SealArguments call l i a) (sizes : Buffers l i a) (used : i.flag ≠ 1)
    (peer : Peer (packetScope l f image)) (tick : Nat) :
    let loan := seal_delegation call site w arch loaded input aad extent
    let env := sealPeer call peer tick loan
    ∃ (out : specification.State) (events : List specification.Event),
      specification.scheduled call env events out ∧ events.length ≤ specification.stepBound call ∧
      specification.result call out ∧
      (∀ event ∈ events, ∀ access ∈ specification.accesses event,
        CallAccess (packetScope l f image) access ∧
          ∀ j state, ¬DataRace access (peer.event j state)) ∧
      CipherReturn (packetScope l f image).protected f.gcm f.ciphertext call.cpu out.2 ∧
      EncodedByteList out.2.mem f.ciphertext.base (cipherList i a) := by
  let loan := seal_delegation call site w arch loaded input aad extent
  let env := sealPeer call peer tick loan
  obtain ⟨out,events,run,bound,result,access,post,data⟩ :=
    seal_return call env args sizes used w.stack arch site.stack site.arg4 extent
      (packetScope l f image).protected
      (fun j t p hp => (peer.schedule.preserves (tick+j) t p hp).symm)
  refine ⟨out,events,run,bound,result,?_,post,data⟩
  intro e he acc hacc
  have grant := loan.access (access e he acc hacc)
  exact ⟨grant,fun j state => borrow_accesses_race_free _ _ _ grant (peer.permitted j state)⟩

end

end Discv5.PacketEncode.RISCV64
