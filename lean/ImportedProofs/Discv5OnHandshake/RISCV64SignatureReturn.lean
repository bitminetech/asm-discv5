import ImportedProofs.Discv5OnHandshake.RISCV64SignatureCases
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

open IDVerify.RISCV64 (SignatureHost signatureInvocation signature_scheduled verify_all)
open PacketEncode.RISCV64 (fixedRegs)

theorem verify_cons {q : Pointers} {j : Nat} {src : Source}
    {rest : List (Part Access)} {post : Machine → Prop}
    (valid : l.Valid d) (arch : l.isa = .riscv64) (bound : j < 32)
    (source : src.Bounded) (reached : Reached i j src)
    (call : AtChild (MessageDecrypt.RISCV64.handshakeAddress linked) l q .verify s)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (peer : q.key = staticKey l src)
    (host : ∃ cpu, ∃ h : SignatureHost l p c.signature s cpu, h.ordinary = c.signatureRAM s)
    (data : VerifyData l i j src (ramView p s))
    (finish : ∀ t value ys n,
      Step c i (.child .verify) s (.verify ys n) t →
      Resume (MessageDecrypt.RISCV64.handshakeAddress linked) l q .verify t →
      fixedRegs t = fixedRegs s → t.regs.get? .x10 = some value →
      VerifyResult l i j src (ramView p s) (ramView p t) value →
      Done c i rest t post) :
    Done c i (.child .verify :: rest) s post := by
  obtain ⟨cpu,h,ram⟩ := host
  have args := IDVerify.RISCV64.signature_args call work state slot peer h.copies.view.regs
  let x := signatureInvocation valid call args (verify_areas valid bound source) h
  obtain ⟨u,z,run⟩ := IDVerify.RISCV64.run_from_loader (fun _ => none) 0
    x.copies x.hash x.sha x.verifier
  obtain ⟨trace,steps,report⟩ := run.reports
  apply Complete.cons ⟨_,_,.verify x rfl ⟨h,rfl,ram⟩ (signature_scheduled x report)⟩
  intro e t step
  cases step with
  | verify y start mapping path =>
    obtain ⟨w,mem,grant⟩ := mapping
    obtain ⟨observed,seen⟩ := path.1
    subst s
    obtain ⟨sa,input,back,fixed,reg,result⟩ :=
      verify_all y valid arch bound source call work state slot peer w mem data observed
    exact ⟨.verify y call work state slot peer reached sa input rfl ⟨w,mem,grant⟩ path
      seen.budget seen.within,
      finish _ _ _ _ (.verify y rfl ⟨w,mem,grant⟩ path) back fixed reg result⟩

end Discv5.OnHandshake.RISCV64
