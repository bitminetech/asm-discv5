import ImportedProofs.Secp256k1LiftX.ARM64.PublicEntry

namespace Discv5.Imported.Secp256k1LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (PublicRegisters call_observation_public needsFlags)
open Crypto.Poly1305.ARM64 (fragment_replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModPow.ARM64 (fixedRegisters PublicFlow operations checkedFlow paired_flow Invocation
  entryRegisters exponentInput)
open Crypto.P256.PointLoad.ARM64 (FieldOp fieldCode fieldRun)

structure CallPublic (s t : State) : Prop where
  pc : s.pc = t.pc
  sp : s.sp = t.sp
  output : s.readReg64 .x19 = t.readReg64 .x19
  table : s.readReg64 .x28 = t.readReg64 .x28

private theorem Call.arguments_public (site : Call) {s t : State} (same : CallPublic s t) :
    site.arguments s = site.arguments t := by
  cases site <;> simp only [Call.arguments, same.pc, same.sp, same.output, same.table]

theorem Call.public_head (site : Call) {s t : State} (same : CallPublic s t)
    (runningS : s.status = .Running) (runningT : t.status = .Running) :
    site.headEvents s = site.headEvents t := by
  let plan := fixedRegisters [] site.setup
  have ops : operations plan = site.setup := by cases site <;> rfl
  have checked : checkedFlow [] plan = true := by cases site <;> decide +kernel
  have flagFree : needsFlags (operations plan) = false := by cases site <;> rfl
  have liveS : (runDecoded (operations plan) s).status = .Running := by
    rw [ops]
    exact (site.prepare s).status.trans runningS
  have liveT : (runDecoded (operations plan) t).status = .Running := by
    rw [ops]
    exact (site.prepare t).status.trans runningT
  have known : PublicRegisters [] s t := ⟨same.pc, same.sp, fun _ h => (List.not_mem_nil h).elim⟩
  have front := (paired_flow plan known (fun h => by rw [flagFree] at h; contradiction) checked liveS liveT).1
  rw [ops] at front
  have left := site.prepare s
  have right := site.prepare t
  have jumpPC : (site.setupState s).pc = (site.setupState t).pc :=
    left.pc.trans ((congrArg (· + 16#64) same.pc).trans right.pc.symm)
  have jumpSP : (site.setupState s).sp = (site.setupState t).sp :=
    left.stack.trans (same.sp.trans right.stack.symm)
  unfold Call.headEvents Call.op
  rw [front, call_observation_public _ jumpPC jumpSP]

private theorem Call.public_entered (site : Call) {s t : State} {base : Word}
    (same : CallPublic s t) (whereS : s.pc = base + BitVec.ofNat 64 (site.offset - 16)) :
    PublicRegisters [0, 1, 2, 3, 30] (site.enteredState s) (site.enteredState t) := by
  have left := site.entered s base whereS
  have right := site.entered t base (same.pc.symm.trans whereS)
  have args := site.arguments_public same
  refine ⟨left.pc.trans right.pc.symm, left.stack.trans (same.sp.trans right.stack.symm), ?_⟩
  intro r hit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hit
  rcases hit with eq | eq | eq | eq | eq <;> subst r
  · exact left.x0.trans ((congrArg Prod.fst args).trans right.x0.symm)
  · exact left.x1.trans ((congrArg (fun x => x.2.1) args).trans right.x1.symm)
  · exact left.x2.trans ((congrArg (fun x => x.2.2) args).trans right.x2.symm)
  · exact left.x3.trans (same.table.trans right.x3.symm)
  · exact left.link.trans right.link.symm

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem leaf_public {initial : Word} (op : FieldOp) {s t : State}
    (same : PublicRegisters [0, 1, 2, 3, 30] s t)
    (locS : s.pc = childAddress initial (fieldChild op))
    (loadS : (images initial (.arithmetic (fieldChild op))).CodeLoaded s.mem)
    (loadT : (images initial (.arithmetic (fieldChild op))).CodeLoaded t.mem)
    (liveS : (fieldRun op s).status = .Running) (liveT : (fieldRun op t).status = .Running) :
    decodedEvents (fieldCode op) s = decodedEvents (fieldCode op) t := by
  have locT := same.pc.symm.trans locS
  cases op with
  | mul =>
    obtain ⟨_, a⟩ := fragment_replay Crypto.P256.ModMul.ARM64.verified_code.2
      (by simpa only [fieldChild, mul_address, BitVec.add_zero] using locS) loadS liveS
    obtain ⟨_, b⟩ := fragment_replay Crypto.P256.ModMul.ARM64.verified_code.2
      (by simpa only [fieldChild, mul_address, BitVec.add_zero] using locT) loadT liveT
    exact a.decoded_events.symm.trans ((Crypto.P256.ModMul.ARM64.public_trace a b same).trans b.decoded_events)
  | add =>
    obtain ⟨_, a⟩ := fragment_replay Crypto.P256.ModAdd.ARM64.verified_code.2.1
      (by simpa using locS) loadS liveS
    obtain ⟨_, b⟩ := fragment_replay Crypto.P256.ModAdd.ARM64.verified_code.2.1
      (by simpa using locT) loadT liveT
    exact a.decoded_events.symm.trans ((Crypto.P256.ModAdd.ARM64.public_trace a b same).trans b.decoded_events)
  | sub =>
    obtain ⟨_, a⟩ := fragment_replay Crypto.P256.ModSub.ARM64.verified_code.2.1
      (by simpa using locS) loadS liveS
    obtain ⟨_, b⟩ := fragment_replay Crypto.P256.ModSub.ARM64.verified_code.2.1
      (by simpa using locT) loadT liveT
    exact a.decoded_events.symm.trans ((Crypto.P256.ModAdd.ARM64.paired_events a b same
      Crypto.P256.ModSub.ARM64.verified_code.2.2).trans b.decoded_events)

theorem Call.public_field (site : Call) (op : FieldOp) (kind : site.child = fieldChild op)
    {base : Word} {s t : State}
    (same : CallPublic s t) (position : s.pc = base + BitVec.ofNat 64 (site.offset - 16))
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (codeS : (images base (.arithmetic site.child)).CodeLoaded s.mem)
    (codeT : (images base (.arithmetic site.child)).CodeLoaded t.mem)
    (doneS : (fieldRun op (site.enteredState s)).status = .Running)
    (doneT : (fieldRun op (site.enteredState t)).status = .Running) :
    site.headEvents s ++ decodedEvents (fieldCode op) (site.enteredState s) =
      site.headEvents t ++ decodedEvents (fieldCode op) (site.enteredState t) := by
  have left := site.entered s base position
  have right := site.entered t base (same.pc.symm.trans position)
  have loc : (site.enteredState s).pc = childAddress base (fieldChild op) := kind ▸ left.pc
  rw [kind] at codeS codeT
  exact congrArg₂ List.append (site.public_head same liveS liveT)
    (leaf_public op (site.public_entered same position) loc (left.memory.symm ▸ codeS)
      (right.memory.symm ▸ codeT) doneS doneT)

theorem power_public {base otherBase : Word} {s t : State}
    (same : CallPublic s t)
    (position : s.pc = base + BitVec.ofNat 64 (Call.squareRoot.offset - 16))
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (placement : base = otherBase)
    (a : Invocation (powAddress base)) (b : Invocation (powAddress otherBase))
    (enterA : CPUProjection a.cpu = CPUProjection (Call.squareRoot.enteredState s))
    (enterB : CPUProjection b.cpu = CPUProjection (Call.squareRoot.enteredState t))
    (power : exponentInput a.cpu = exponentInput b.cpu) :
    Call.squareRoot.headEvents s ++ a.trace = Call.squareRoot.headEvents t ++ b.trace := by
  subst otherBase
  have entry := Call.squareRoot.public_entered same position
  have regs (r : Arm64.Reg) : a.cpu.readReg64 r = (Call.squareRoot.enteredState s).readReg64 r ∧
      b.cpu.readReg64 r = (Call.squareRoot.enteredState t).readReg64 r := by
    constructor
    · simpa only [projection_read64] using congrArg (·.readReg64 r) enterA
    · simpa only [projection_read64] using congrArg (·.readReg64 r) enterB
  have locA : a.cpu.pc = (Call.squareRoot.enteredState s).pc :=
    by simpa only [projection_pc] using congrArg State.pc enterA
  have locB : b.cpu.pc = (Call.squareRoot.enteredState t).pc :=
    by simpa only [projection_pc] using congrArg State.pc enterB
  have stackA : a.cpu.sp = (Call.squareRoot.enteredState s).sp :=
    by simpa only [projection_sp] using congrArg State.sp enterA
  have stackB : b.cpu.sp = (Call.squareRoot.enteredState t).sp :=
    by simpa only [projection_sp] using congrArg State.sp enterB
  have known : PublicRegisters [0, 1, 2, 3, 30] a.cpu b.cpu :=
    ⟨locA.trans (entry.pc.trans locB.symm), stackA.trans (entry.stack.trans stackB.symm),
      fun r hit => (regs (.gpr r)).1.trans ((entry.values r hit).trans (regs (.gpr r)).2.symm)⟩
  have registers : PublicRegisters entryRegisters a.cpu b.cpu :=
    ⟨known.pc, known.stack, fun r hit => known.values r (by
      simp only [entryRegisters, List.mem_cons, List.not_mem_nil, or_false] at hit ⊢
      rcases hit with eq | eq | eq | eq <;> simp [eq])⟩
  have link : a.cpu.readReg64 .lr = b.cpu.readReg64 .lr := known.values 30#5 (by decide)
  exact congrArg₂ List.append (Call.squareRoot.public_head same liveS liveT)
    (Invocation.public_trace ⟨registers, link, power⟩)

end Discv5.Imported.Secp256k1LiftX.ARM64
