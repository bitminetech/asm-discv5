import ImportedProofs.Discv5OnMessagePacket.ARM64Back
import ImportedProofs.Discv5OnMessagePacket.ARM64Held
import ImportedProofs.Discv5OnMessagePacket.ARM64Preserve
import ImportedProofs.Discv5OnMessagePacket.Ingress
import ImportedProofs.Discv5PacketEncode.ARM64Platform

namespace Discv5.OnMessagePacket.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 2000000

open SendMessage (Layout)
open PacketEncode (SameBytes)


open PacketEncode.ARM64 (fixedRegs platform_of_kept)
open SendMessage.ARM64 (FindHost)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {base slot : Address} {s : State}

theorem AtChild.ptr {port : Port} (start : AtChild base l slot port s)
    (arch : l.isa = .arm64) : s.sp = l.sp - 96#64 := by
  rw [start.sp]
  simp [callSP,saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]

theorem AtChild.session_run {code : Address → Prop}
    (start : AtChild base l slot .session s)
    (v : l.Valid d) (sep : SendMessage.CodeSeparate l code)
    (arch : l.isa = .arm64) (reply : l.origin = .reply)
    (table : PeerTable i d) (data : Reply.Before s.mem l d)
    (host : FindHost l code s) :
    SessionFind.ARM64.Entry s ∧
    ∃ t es, SessionFind.ARM64.Completed s t es ∧ es.length ≤ 121113 ∧
      t.readReg64 (.gpr 0) = located l i ∧ Resume base l slot .session t ∧
      (∀ e ∈ es, SessionFind.ARM64.Granted s e) ∧
      Intact l s.mem t.mem ∧
      SameBytes s.mem t.mem (OnMessagePacket.saves l) ∧
      fixedRegs t = fixedRegs s := by
  have child := (resume_call (l := l) (by rw [arch]; decide)).2
  obtain ⟨entry,t,es,path,steps,result,abi,safe,frame⟩ :=
    search_completed v sep arch start.live (start.sp.trans child)
      table reply start.args.2.1 (session_data data) host
  obtain ⟨before,saved⟩ := search_held (s := s) (t := t) v start.sp frame
  refine ⟨entry,t,es,path,steps,result,(scan_back start.live abi).resume arch start,
    safe,before,saved,?_⟩
  exact platform_of_kept abi.2.2.1 (abi.2.2.2 18 rfl)

theorem AtChild.scan_run {pass : Pass}
    (start : AtChild base l slot pass.port s)
    (v : l.Valid d) (arch : l.isa = .arm64)
    (data : ChallengeView l i (pass.slots i) s.mem)
    (host : ChallengeFind.ARM64.PacketHost l s) :
    ChallengeFind.ARM64.Entry s ∧
    ∃ t es, ChallengeFind.ARM64.Completed s t es ∧ es.length ≤ 15519 ∧
      t.readReg64 (.gpr 0) = choice l (pass.result i) ∧ Resume base l slot pass.port t ∧
      (∀ e ∈ es, ChallengeFind.ARM64.Granted s e) ∧
      ScanFrame l s.mem t.mem ∧
      SameBytes s.mem t.mem (OnMessagePacket.saves l) ∧
      (∀ k < 32, t.mem.read64 ((challengeSlot l k).base + 64) = pass.sent i k) ∧
      fixedRegs t = fixedRegs s := by
  have aligned : s.sp.toNat % 16 = 0 := by
    rw [start.sp]
    exact start.aligned
  obtain ⟨entry,t,es,path,steps,result,abi,safe,frame,_,sent⟩ :=
    ChallengeFind.ARM64.packet_completed v arch start.args.2.1 data
      start.live (start.ptr arch) aligned host
  refine ⟨entry,t,es,path,steps,result,(scan_back start.live abi).resume arch start,safe,
    ChallengeFind.ARM64.packet_frame (t := t) v arch start.args.2.1 data (start.ptr arch)
      frame,
    ChallengeFind.ARM64.scan_saved (t := t) v arch start.args.2.1 data (start.ptr arch)
      frame,sent,?_⟩
  exact platform_of_kept abi.2.2.1 (abi.2.2.2 18 rfl)

end Discv5.OnMessagePacket.ARM64
