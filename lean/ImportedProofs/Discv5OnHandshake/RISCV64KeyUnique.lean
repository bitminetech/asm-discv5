import ImportedProofs.Discv5OnHandshake.RISCV64Ledger

namespace Discv5.OnHandshake.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open OnMessagePacket (Intact resumeSP PacketData)

open OnMessagePacket (marker challengeSlot)

open RequestDispatch (Chain)
open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory)
open Crypto.RISCV64 (CPU)

open PacketEncode.RISCV64 (ramView)
open OnMessagePacket.RISCV64 (Projection)

variable {p : Placement} {linked : LinkedImage} {l : Layout} {code : Word → Prop} {d : SendMessage.Input}
  {b : HandleMessage.Directory} {initial s t u : Machine} {i : Input} {c : Driver p linked l code d b initial}

open DeriveKeys.RISCV64 (World Physical buffers inputs)
open private projected from ImportedProofs.Discv5OnHandshake.RISCV64KeyPair

/-- Different virtual proof contexts for the same physical invocation
    have the same idle-schedule retirements up to the caller's link. -/
theorem physical_return {w z : World} {m n u : Machine} {h j tick : Nat}
    (lr : w.initial.reg 1 = z.initial.reg 1)
    (one : Physical (w := w) (fun _ => none) tick m h n)
    (two : Physical (w := z) (fun _ => none) tick m j u)
    (first : n.regs.get? .PC = some (w.initial.reg 1))
    (last : u.regs.get? .PC = some (z.initial.reg 1)) : n = u := by
  induction one generalizing j with
  | nil =>
    cases two with
    | nil => rfl
    | cons before => exact (before (first.trans (congrArg some lr))).elim
  | cons before retired _ ih =>
    cases two with
    | nil => exact (before (last.trans (congrArg some lr.symm))).elim
    | cons _ other rest =>
      have same := (EStateM.Result.ok.inj (retired.symm.trans other)).2
      cases same
      exact ih rest first

theorem derive_segment {s t ys q j src}
      (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .derive s)
      (work : q.work = l.scratch.base)
      (state : q.state = l.state)
      (slot : q.slot = (challengeSlot l j).base)
      (signed : Authenticator i j src)
      (data : (keyBuffers l j).input (ramView p s) = derivation i j)
      (path : DeriveKeys.RISCV64.Derived c.derive (MessageDecrypt.RISCV64.handshakeAddress linked) l q i j p s t ys) :
    Segment c i [.child .derive] s t := by
  obtain ⟨x,entry,input,run,report⟩ := path.model
  obtain ⟨pc,sp,lr,args⟩ := projected (c := x) entry call work state slot
  have viewX : inputs x.cpu = (buffers x.cpu).input (ramView p s) := by rw [input,args,data]
  refine Block.single (.derive x entry viewX run report) (.derive call work state slot signed data path) ?_
  intro e v other
  cases other with
  | derive y start viewY alt logY =>
    obtain ⟨pc',sp',lr',args'⟩ := projected (c := y) start call work state slot
    have pub : DeriveKeys.RISCV64.Public x.cpu y.cpu := by
      refine ⟨pc.trans pc'.symm,sp.trans sp'.symm,lr.trans lr'.symm,args.trans args'.symm,?_⟩
      rw [input,viewY,args',data]
      exact ⟨rfl,rfl⟩
    have logs := DeriveKeys.RISCV64.Invocation.public x y report logY pub
    have left := run.1
    have right := alt.1
    rw [entry] at left
    rw [start] at right
    cases physical_return pub.link left right run.2 alt.2
    cases logs
    exact ⟨rfl,rfl⟩

end Discv5.OnHandshake.RISCV64
