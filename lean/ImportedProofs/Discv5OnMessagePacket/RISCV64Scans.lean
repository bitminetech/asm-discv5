import ImportedProofs.Discv5OnMessagePacket.RISCV64Back
import ImportedProofs.Discv5OnMessagePacket.RISCV64Held
import ImportedProofs.Discv5OnMessagePacket.RISCV64Preserve
import ImportedProofs.Discv5OnMessagePacket.Ingress
import ImportedProofs.Discv5PacketEncode.RISCV64Platform

namespace Discv5.OnMessagePacket.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine Site Encoding link)
open Discv5.Bucket.RISCV64 (Placement view stack stackPointer savedGpr Stable Access observe Frame)
open Discv5.NodeAdd.RISCV64 (Kept volatile branchState)
open Discv5.SetEndpoint.RISCV64 (decodeGPR branchTaken)
open Discv5.Bucket.RISCV64 (advanceData)

set_option maxRecDepth 38000
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)
open PacketEncode.RISCV64 (ramView)


open PacketEncode.RISCV64 (fixedRegs)
open SendMessage.RISCV64 (FindHost)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {base slot : Address} {s : Machine}
variable {p : Placement}

theorem AtChild.ptr {port : Port} (start : AtChild base l slot port s)
    (arch : l.isa = .riscv64) : s.regs.get? .x2 = some (l.sp - 112#64) := by
  rw [start.sp]
  simp [callSP,saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]

theorem AtChild.session_run {code : Address → Prop}
    (start : AtChild base l slot .session s)
    (v : l.Valid d) (sep : SendMessage.CodeSeparate l code)
    (arch : l.isa = .riscv64) (reply : l.origin = .reply)
    (table : PeerTable i d) (data : Reply.Before (ramView p s) l d)
    (mapping : ∀ q, Retained l q → ∀ b, l.stack.Contains b ∨ l.stateArea.Contains b →
      p.physical q = p.physical b → q = b)
    (host : FindHost l code p (childPC base (targetChild .session)) s) :
    SessionFind.RISCV64.Entry p s (childPC base (targetChild .session)) ∧
    ∃ t es, SessionFind.RISCV64.Completed (childPC base (targetChild .session)) s t es ∧ es.length ≤ 153382 ∧
      t.regs.get? .x10 = some (located l i) ∧ Resume base l slot .session t ∧
      (∀ e ∈ es, SessionFind.RISCV64.Granted p s (childPC base (targetChild .session)) e) ∧
      Intact l (ramView p s) (ramView p t) ∧
      SameBytes (ramView p s) (ramView p t) (OnMessagePacket.saves l) ∧
      fixedRegs t = fixedRegs s := by
  have child := (resume_call (l := l) (by rw [arch]; decide)).2
  obtain ⟨entry,t,es,path,steps,result,abi,safe,frame⟩ :=
    search_completed v sep arch start.pc (start.sp.trans (congrArg some child)) start.link
      table reply start.args.2.1 (session_data data) host
  obtain ⟨before,saved⟩ := search_held (s := s) (t := t) (p := p) v
    (by rw [SessionFind.RISCV64.stackPointer,start.sp]; rfl)
    (fun q h b st => mapping q h b (.inl st)) frame
  refine ⟨entry,t,es,path,steps,result,(scan_back start.link abi).resume arch start,
    safe,before,saved,?_⟩
  exact Prod.ext (abi.2.2.2.registers .x3 rfl) (abi.2.2.2.registers .x4 rfl)

theorem AtChild.scan_run {pass : Pass}
    (start : AtChild base l slot pass.port s)
    (v : l.Valid d) (arch : l.isa = .riscv64)
    (data : ChallengeView l i (pass.slots i) (ramView p s))
    (mapping : ∀ q, Retained l q → ∀ b, l.stack.Contains b ∨ l.stateArea.Contains b →
      p.physical q = p.physical b → q = b)
    (host : ChallengeFind.RISCV64.PacketHost l p s (childPC base (targetChild pass.port))) :
    ChallengeFind.RISCV64.Entry p s (childPC base (targetChild pass.port)) ∧
    ∃ t es, ChallengeFind.RISCV64.Completed (childPC base (targetChild pass.port)) s t es ∧ es.length ≤ 20000 ∧
      t.regs.get? .x10 = some (choice l (pass.result i)) ∧ Resume base l slot pass.port t ∧
      (∀ e ∈ es, ChallengeFind.RISCV64.Granted p s (childPC base (targetChild pass.port)) e) ∧
      ScanFrame l (ramView p s) (ramView p t) ∧
      SameBytes (ramView p s) (ramView p t) (OnMessagePacket.saves l) ∧
      (∀ k < 32, (ramView p t).read64 ((challengeSlot l k).base + 64) = pass.sent i k) ∧
      fixedRegs t = fixedRegs s := by
  have aligned : (ChallengeFind.RISCV64.stackPointer s).toNat % 16 = 0 := by
    rw [ChallengeFind.RISCV64.stackPointer,start.sp]
    exact start.aligned
  obtain ⟨entry,t,es,path,steps,result,abi,safe,frame,sent⟩ :=
    ChallengeFind.RISCV64.packet_completed v arch start.args.2.1 data
      start.pc (start.ptr arch) start.link aligned host
  have back : Back s t := by
    obtain ⟨pc,sp,regs,_⟩ := abi
    refine ⟨?_,sp,regs 11 (by decide),regs 2 (by decide),regs 3 (by decide),regs 4 (by decide)⟩
    rw [pc,LogDistance.RISCV64.link,start.link]
    rfl
  refine ⟨entry,t,es,path,steps,result,back.resume arch start,safe,
    ChallengeFind.RISCV64.packet_frame (t := t) v arch start.args.2.1 data (start.ptr arch)
      (fun q h => mapping q (.inl h)) frame,
    ChallengeFind.RISCV64.scan_saved (t := t) v arch start.args.2.1 data (start.ptr arch)
      (fun q h => mapping q (.inr h)) frame,sent,?_⟩
  exact Prod.ext (abi.2.2.2.registers .x3 rfl) (abi.2.2.2.registers .x4 rfl)

end Discv5.OnMessagePacket.RISCV64
