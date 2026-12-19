import ImportedProofs.Discv5OnHandshake.RISCV64SignatureCases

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

variable {k : LinkLayout} {base : OnHandshake.Word} {l : Layout} {q r : Pointers}
  {i i' : OnHandshake.Input} {j : Nat} {src : Source}

/-- Both reports are for the supplied physical runs, including the original
    final Sail machines, logical outputs and schedules. -/
theorem same_run_reports (a b : Invocation k)
    {t u : Machine} (left : t = a.entered) (right : u = b.entered)
    (call : AtChild base l q .verify t) (other : AtChild base l r .verify u)
    (sa : SignatureArgs l j src a.cpu) (sb : SignatureArgs l j src b.cpu)
    (input : inputs a.cpu = identity i j src) (input' : inputs b.cpu = identity i' j src)
    (key : src.key i = src.key i') (challenge : i.challenge j = i'.challenge j)
    (ephemeral : (identity i j src).ephemeralKey = (identity i' j src).ephemeralKey)
    (signature : (identity i j src).signature = (identity i' j src).signature)
    (recipient : i.recipient = i'.recipient)
    {endA endB : Machine} {logicalA logicalB : CPU}
    {envA : a.Environment} {envB : b.Environment} {tickA tickB : Nat}
    (runA : ObservedInvocation a.layout a.ordinary k envA tickA a.entered endA a.cpu logicalA)
    (runB : ObservedInvocation b.layout b.ordinary k envB tickB b.entered endB b.cpu logicalB) :
    ∃ trace steps, ReportedInvocation runA trace steps ∧ ReportedInvocation runB trace steps ∧
      a.Scheduled envA tickA trace steps endA logicalA ∧ b.Scheduled envB tickB trace steps endB logicalB ∧
      steps ≤ invocationBound ∧ (∀ e ∈ trace, e.Within a.layout.observed) ∧
      (∀ e ∈ trace, e.Within b.layout.observed) := by
  subst t u
  have lr (c : Invocation k) {p : Pointers} (h : AtChild base l p .verify c.entered) :
      c.cpu.reg 1 = OnHandshake.RISCV64.sitePC base (OnHandshake.RISCV64.resumeSite .verify) := by
    have z : (c.entered.regs.get? .x1).map id = some (c.cpu.reg 1) := c.copies.view.regs.gprs 1
    rw [h.link] at z
    exact (Option.some.inj z).symm
  have sp (c : Invocation k) {p : Pointers} (h : AtChild base l p .verify c.entered) :
      c.cpu.reg 2 = callSP l := by
    have z : (c.entered.regs.get? .x2).map id = some (c.cpu.reg 2) := c.copies.view.regs.gprs 2
    rw [h.sp] at z
    exact (Option.some.inj z).symm
  suffices same : PublicInput a.cpu b.cpu by
    obtain ⟨trace,steps,r1,r2⟩ := runA.public_reports runB same
    exact ⟨trace,steps,r1,r2,signature_scheduled a r1,signature_scheduled b r2,
      r1.budget,r1.within,r2.within⟩
  refine ⟨a.copies.pc.trans b.copies.pc.symm,(sp a call).trans (sp b other).symm,
    (lr a call).trans (lr b other).symm,
    sa.key.trans sb.key.symm,sa.challenge.trans sb.challenge.symm,sa.header.trans sb.header.symm,
    sa.dest.trans sb.dest.symm,sa.out.trans sb.out.symm,?_,?_,?_,?_,?_⟩
  all_goals rw [input,input']
  · exact key
  · exact challenge
  · exact ephemeral
  · exact recipient
  · exact signature

end Discv5.IDVerify.RISCV64
