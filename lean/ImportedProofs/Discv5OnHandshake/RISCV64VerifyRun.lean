import ImportedProofs.Discv5PacketEncode.Updates
import ImportedProofs.Discv5OnHandshake.RISCV64VerifyEntry
import ImportedProofs.Discv5OnHandshake.VerifyResult

namespace Discv5.IDVerify.RISCV64
open OnHandshake (Pointers Source VerifyAreas VerifyData staticKey staticRegion verdict
  keyBuffers decodedHeader identity verify_areas VerifyRead)
open OnHandshake.RISCV64 (AtChild Resume Back)
open SendMessage (Layout Within)
open OnMessagePacket (challengeSlot callSP childArea local_slice Retained retained_outside)
open PacketEncode.RISCV64 (fixedRegs ramView view_word)
open AES128GHASH.RV64 (octets)
open Crypto.Baseline (Region)
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Bucket.RISCV64 (Placement)
set_option maxRecDepth 25000
set_option maxHeartbeats 2200000

variable {base : OnHandshake.Word} {l : Layout} {d : SendMessage.Input} {q : Pointers}
  {i : OnHandshake.Input} {j : Nat} {src : Source} {s : CPU} {k : LinkLayout} {t : Machine} {p : Placement}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open SendMessage (offset_within offsets_apart disjoint_flip)
open SendMessage.Layout (atOffset)
open OnMessagePacket (packet_stack)

open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform VirtualState SamePermission)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Hash.RISCV64 (RawDigestLoans wrapperFrame wrapperStack)
open Discv5.Imported.Secp256k1Verify.RISCV64 (destination)

theorem SignatureHost.byte (host : SignatureHost l p k t s)
    {u : Machine} {z : CPU} (view : VirtualState host.memory u z)
    (a : Addr) (keep : Retained l a) : (ramView p u).read8 a = z.mem.read8 a := by
  have same := view.ram a (host.copies.visible _ (.inr (.inl keep)))
  rw [host.mapping _ keep] at same
  exact same

private theorem read1 (s : RegisterMachine) : readGpr s 1 = s.regs.get? .x1 := by
  change (s.regs.get? .x1).map id = _
  rw [Option.map_id]; rfl

private theorem read2 (s : RegisterMachine) : readGpr s 2 = s.regs.get? .x2 := by
  change (s.regs.get? .x2).map id = _
  rw [Option.map_id]; rfl

private theorem read3 (s : RegisterMachine) : readGpr s 3 = s.regs.get? .x3 := by
  change (s.regs.get? .x3).map id = _
  rw [Option.map_id]; rfl

private theorem read4 (s : RegisterMachine) : readGpr s 4 = s.regs.get? .x4 := by
  change (s.regs.get? .x4).map id = _
  rw [Option.map_id]; rfl

private theorem read9 (s : RegisterMachine) : readGpr s 9 = s.regs.get? .x9 := by
  change (s.regs.get? .x9).map id = _
  rw [Option.map_id]; rfl

private theorem read10 (s : RegisterMachine) : readGpr s 10 = s.regs.get? .x10 := by
  change (s.regs.get? .x10).map id = _
  rw [Option.map_id]; rfl

private theorem read18 (s : RegisterMachine) : readGpr s 18 = s.regs.get? .x18 := by
  change (s.regs.get? .x18).map id = _
  rw [Option.map_id]; rfl

private theorem read19 (s : RegisterMachine) : readGpr s 19 = s.regs.get? .x19 := by
  change (s.regs.get? .x19).map id = _
  rw [Option.map_id]; rfl

private theorem read20 (s : RegisterMachine) : readGpr s 20 = s.regs.get? .x20 := by
  change (s.regs.get? .x20).map id = _
  rw [Option.map_id]; rfl

private theorem read21 (s : RegisterMachine) : readGpr s 21 = s.regs.get? .x21 := by
  change (s.regs.get? .x21).map id = _
  rw [Option.map_id]; rfl

private theorem read26 (s : RegisterMachine) : readGpr s 26 = s.regs.get? .x26 := by
  change (s.regs.get? .x26).map id = _
  rw [Option.map_id]; rfl

theorem signature_return {out : Machine} {logical : CPU}
    (before : RegistersAgree t s) (after : RegistersAgree out logical)
    (abi : WrapperReturnABI s logical) :
    Back t out ∧ fixedRegs out = fixedRegs t ∧ out.regs.get? .x10 = some (logical.reg 10) := by
  have keep (r : Reg) (same : logical.reg r = s.reg r) :
      readGpr out r = readGpr t r := by rw [after.gprs,before.gprs,same]
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_⟩,Prod.ext ?_ ?_,?_⟩
  · rw [← read1,before.gprs,after.pc,abi.continuation]
  · rw [← read2,← read2]; exact keep 2 abi.stack
  · rw [← read26,← read26]; exact keep 26 (abi.saves (26,88) (by decide))
  · rw [← read19,← read19]; exact keep 19 (abi.saves (19,32) (by decide))
  · rw [← read9,← read9]; exact keep 9 (abi.saves (9,16) (by decide))
  · rw [← read18,← read18]; exact keep 18 (abi.saves (18,24) (by decide))
  · rw [← read21,← read21]; exact keep 21 (abi.saves (21,48) (by decide))
  · rw [← read20,← read20]; exact keep 20 (abi.saves (20,40) (by decide))
  · change out.regs.get? .x3 = t.regs.get? .x3
    rw [← read3,← read3]; exact keep 3 abi.gp
  · change out.regs.get? .x4 = t.regs.get? .x4
    rw [← read4,← read4]; exact keep 4 abi.tp
  · rw [← read10,after.gprs]

theorem signature_scheduled {linked : LinkLayout} (c : Invocation linked)
    {env : c.Environment} {tick : Nat} {out : RegisterMachine} {logical : CPU}
    {run : ObservedInvocation c.layout c.ordinary linked env tick c.entered out c.cpu logical}
    {trace : List Access} {steps : Nat} (report : ReportedInvocation run trace steps) :
    c.Scheduled env tick trace steps out logical := by
  refine ⟨⟨run, report⟩, run.view.regs.pc.trans (congrArg some run.result.abi.continuation), ?_⟩
  intro width nonempty fetched
  have seen := report.within (.fetch (c.cpu.reg 1) width) fetched 0 nonempty
  exact c.continuationApart (by simpa using seen)

theorem verify_run (v : l.Valid d) (arch : l.isa = .riscv64)
    (bound : j < 32) (source : src.Bounded) (call : AtChild base l q .verify t)
    (work : q.work = l.scratch.base) (state : q.state = l.state)
    (slot : q.slot = (challengeSlot l j).base) (peer : q.key = staticKey l src)
    (host : SignatureHost l p k t s) (data : VerifyData l i j src (ramView p t)) :
    ∃ (c : Invocation k) (out : Machine) (logical : CPU) (trace : List Access) (steps : Nat),
      c.entered = t ∧ c.cpu = s ∧ inputs c.cpu = identity i j src ∧
      c.Scheduled (fun _ => none) 0 trace steps out logical ∧
      Complete s logical ∧ steps ≤ invocationBound ∧
      (∀ a ∈ trace, a.Within host.memory.observed) ∧
      RAMFrame host.ordinary t out ∧ SystemRegistersAgree t out ∧
      Resume base l q .verify out ∧ fixedRegs out = fixedRegs t ∧
      out.regs.get? .x10 = some (logical.reg 10) ∧
      OnHandshake.VerifyResult l i j src (ramView p t) (ramView p out) (logical.reg 10) := by
  have args := signature_args call work state slot peer host.copies.view.regs
  have area := verify_areas v bound source
  let c := signatureInvocation v call args area host
  have input := args.native (data.advance area (fun a x =>
    (host.byte host.copies.view _ (.inl x)).symm))
  obtain ⟨out,z,run⟩ := run_from_loader (fun _ => none) 0 c.copies c.hash c.sha c.verifier
  obtain ⟨trace,steps,report⟩ := run.reports
  have res : Complete s z := run.result
  have view : VirtualState host.memory out z := run.view
  obtain ⟨back,fixed,code⟩ := signature_return host.copies.view.regs view.regs res.abi
  have st := verify_stack v (host.stack call) call.aligned
  have dest := args.regions.2.2.2.2
  have inout (a : Addr) (x : (verdict l).Contains a) : Retained l a :=
    .inl (.inl (area.result.2 a x))
  refine ⟨c,out,z,trace,steps,rfl,rfl,input,signature_scheduled c report,res,report.budget,report.within,
    run.ram,run.system,back.resume arch call,fixed,code,?_,?_,?_,?_⟩
  · rw [res.status,input]
  · intro b test
    have word := res.validKey b (input ▸ test)
    rw [args.out] at word
    refine Eq.trans (PacketEncode.read64_agrees ?_) word
    intro u hu
    exact host.byte view _ (inout _ (caller_region_contains_offset _ area.result.1 u hu))
  · intro bad a ha
    rw [host.byte view _ (inout _ ha),host.byte host.copies.view _ (inout _ ha)]
    exact res.badKey (input ▸ bad) a (by rw [dest]; exact ha)
  · intro a keep miss
    rw [host.byte view _ keep,host.byte host.copies.view _ keep]
    exact run.read_only a (host.copies.visible _ (.inr (.inl keep)))
      (st.readOnly v (host.stack call) keep (by rw [dest]; exact miss))

end Discv5.IDVerify.RISCV64
