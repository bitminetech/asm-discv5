import Proofs.Discv5IDVerifyARM64ScheduledResult
import Proofs.Discv5IDVerifyARM64PublicPayload

namespace Discv5.IDVerify.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModPow.ARM64 (address)
open Discv5.Hash.ARM64 (ScheduledPath observation)
open Discv5.Imported

private theorem hash_registers_public {s t a b : State}
    (same : PublicGeometry s t) (left : HashRegisters s a) (right : HashRegisters t b) :
    Discv5.Hash.ARM64.PublicEq a b := by
  have count : a.readReg64 .x1 = b.readReg64 .x1 := BitVec.eq_of_toNat_eq (left.count.trans right.count.symm)
  exact ⟨left.source.trans ((congrArg (· - 288#64) same.stack).trans right.source.symm), count,
    left.destination.trans ((congrArg (fun sp => sp - 288#64 + 160#64) same.stack).trans right.destination.symm),
    left.stack.trans ((congrArg (· - 288#64) same.stack).trans right.stack.symm),
    left.selector.trans right.selector.symm,
    left.link.trans ((congrArg (· + 0x80#64) same.pc).trans right.link.symm)⟩

private theorem verify_input_public {layout : LinkLayout} {s t a b x y : State}
    {ta tb : List InstructionObservation} (same : PublicInput s t)
    (left : VerifyExecution layout s a (verifyChild layout s a) x ta)
    (right : VerifyExecution layout t b (verifyChild layout t b) y tb) :
    Secp256k1Verify.ARM64.WrapperPublic (verifyChild layout s a) (verifyChild layout t b) := by
  have fields : Secp256k1Verify.ARM64.entryInput (verifyChild layout s a) =
      Secp256k1Verify.ARM64.entryInput (verifyChild layout t b) := by
    rw [verify_input_of_octets, verify_input_of_octets, left.key, right.key, left.signature, right.signature,
      digest_octets left.digest, digest_octets right.digest, same.keyBytes, same.digest, same.signatureBytes]
  have a := left.registers
  have b := right.registers
  have g := same.geometry
  exact ⟨a.pc.trans ((congrArg (fun pc => verifyAddress pc layout) g.pc).trans b.pc.symm),
    a.sp.trans ((congrArg (· - 288#64) g.stack).trans b.sp.symm),
    a.key.trans (g.key.trans b.key.symm),
    a.digest.trans ((congrArg (fun sp => sp - 288#64 + 160#64) g.stack).trans b.digest.symm),
    a.signature.trans ((congrArg (· + 96#64) g.header).trans b.signature.symm),
    a.output.trans (g.output.trans b.output.symm),
    a.link.trans ((congrArg (· + 0x94#64) g.pc).trans b.link.symm),
    congrArg Secp256k1Verify.Input.tag fields, congrArg Secp256k1Verify.Input.x fields,
    congrArg Secp256k1Verify.Input.hash fields, congrArg Secp256k1Verify.Input.r fields,
    congrArg Secp256k1Verify.Input.s fields⟩

private theorem status_public {s t : State}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (status : s.readReg64 .x0 = t.readReg64 .x0) :
    statusEvents s = statusEvents t := by
  have branch (u : State) : instructionObservation statusBranch u =
      observation u.pc (if u.readReg64 .x0 = 0 then u.pc + 8 else u.pc + 4) u.sp u.sp := by
    unfold instructionObservation
    change observation u.pc (runDecoded [statusBranch] u).pc u.sp
      (runDecoded [statusBranch] u).sp = _
    rw [status_branch_effect]
    split <;> rfl
  have mov (u : State) : instructionObservation (.moveWide .W64 .MOVZ .x0 2 0) u.advancePC =
      observation (u.pc + 4) (u.pc + 4 + 4) u.sp u.sp := rfl
  unfold statusEvents
  rw [branch s, branch t, mov s, mov t, status, pc, sp]

private theorem exit_public {layout : LinkLayout} {s t a b x y : State}
    (same : PublicInput s t)
    (beforeA : Verified layout s a) (beforeB : Verified layout t b)
    (left : ExitExecution layout s a x) (right : ExitExecution layout t b y) :
    statusEvents a ++ decodedEvents leave (translateStatus a) =
      statusEvents b ++ decodedEvents leave (translateStatus b) := by
  have g := same.geometry
  have pc := beforeA.continuation.trans ((congrArg (· + 0x94#64) g.pc).trans beforeB.continuation.symm)
  have sp := beforeA.stack.trans ((congrArg (· - 288#64) g.stack).trans beforeB.stack.symm)
  have status := beforeA.result.trans ((congrArg (fun result : Secp256k1Verify.Result => BitVec.ofNat 64 result.status) same.result).trans beforeB.result.symm)
  have pc' := (translate_effect a).pc.trans ((congrArg (· + 8#64) pc).trans (translate_effect b).pc.symm)
  have sp' := (translate_effect a).stack.trans (sp.trans (translate_effect b).stack.symm)
  have release (u : State) : instructionObservation (address .sp .sp 192) u =
      observation u.pc (u.pc + 4) u.sp (u.sp + 192) := by
    unfold instructionObservation
    change observation u.pc (runDecoded [address .sp .sp 192] u).pc u.sp
      (runDecoded [address .sp .sp 192] u).sp = _
    rw [pop_effect]
    rfl
  rw [status_public pc sp status, exit_observations left.access, exit_observations right.access,
    release, release, left.savedLink, right.savedLink, pc', sp', g.link]

set_option maxHeartbeats 10000000 in
theorem public_serial {layout : LinkLayout} {s t : State}
    (entryA : CallerEntry layout s) (entryB : CallerEntry layout t)
    (digestA : DigestLinked layout s) (digestB : DigestLinked layout t)
    (verifierA : VerifyLinked layout s) (verifierB : VerifyLinked layout t) (same : PublicInput s t) :
    ∃ events x y,
      FetchedTrace (program s.pc layout) s events x ∧ FetchedTrace (program t.pc layout) t events y ∧
      x.pc = s.readReg64 .lr ∧ y.pc = t.readReg64 .lr := by
  have g := same.geometry
  obtain ⟨payloadA, _, bodyA, pcA, bytesA, _, _, _, _, _, _, _, copyA⟩ := entryA.copyPayload
  obtain ⟨payloadB, _, bodyB, pcB, bytesB, _, _, _, _, _, _, _, copyB⟩ := entryB.copyPayload
  have copySame := copyA.public entryA entryB g copyB
  obtain ⟨_, regsA, childA, setupA⟩ := prepareHash entryA bodyA pcA
  obtain ⟨_, regsB, childB, setupB⟩ := prepareHash entryB bodyB pcB
  have hashSetupSame : decodedEvents hashCode payloadA ++
      [instructionObservation (Call.digest.instruction layout) (hashSetup payloadA)] =
      decodedEvents hashCode payloadB ++ [instructionObservation (Call.digest.instruction layout) (hashSetup payloadB)] := by
    have startPC := pcA.trans ((congrArg (· + 0x6c#64) g.pc).trans pcB.symm)
    have startSP := bodyA.sp.trans ((congrArg (· - 288#64) g.stack).trans bodyB.sp.symm)
    rw [hash_setup_public startPC startSP]
    change _ ++ [instructionObservation (.bl _) _] = _ ++ [instructionObservation (.bl _) _]
    rw [branch_link_public (s := hashSetup payloadA) (t := hashSetup payloadB)
      (congrArg (· + 16#64) startPC) startSP]
  obtain ⟨hashedA, _, hashA, ta, execA⟩ := hashRun entryA digestA childA regsA (hashInput regsA bytesA)
  obtain ⟨hashedB, _, hashB, tb, execB⟩ := hashRun entryB digestB childB regsB (hashInput regsB bytesB)
  have hashCommon := hash_registers_public g regsA regsB
  have hashPathA := hashPhysical execA.entry execA.result
  have hashPathB := hashPhysical execB.entry execB.result
  have hashSame : hashObservations (hashChild layout s payloadA) ta =
      hashObservations (hashChild layout t payloadB) tb := by
    have imageSame := congrArg hashAddress g.pc
    have copyBase := congrArg copyAddress g.pc
    have sha := congrArg (hashShaAddress layout) g.pc
    have keccak := congrArg (hashKeccakAddress layout) g.pc
    have entry : Discv5.Hash.ARM64.Entry (hashAddress s.pc) (copyAddress s.pc)
        (hashShaAddress layout s.pc) (hashKeccakAddress layout s.pc) (hashCalls layout)
        (hashChild layout t payloadB) := by
      rw [imageSame, copyBase, sha, keccak]
      exact execB.entry
    have result : Discv5.Hash.ARM64.Completed (hashAddress s.pc) (copyAddress s.pc)
        (hashShaAddress layout s.pc) (hashKeccakAddress layout s.pc) (hashCalls layout)
        (hashChild layout t payloadB) hashedB tb := by
      rw [imageSame, copyBase, sha, keccak]
      exact execB.result
    exact hashPublic regsA.pc (regsB.pc.trans imageSame.symm) execA.entry entry execA.result result hashCommon
  obtain ⟨verifiedA, _, vA, va, verA⟩ := runVerify entryA verifierA hashA
  obtain ⟨verifiedB, _, vB, vb, verB⟩ := runVerify entryB verifierB hashB
  have verdict := verifier_public (verify_input_public same verA verB)
    verA.entry verB.entry verA.curve verB.curve verA.run verB.run verA.returnSite verB.returnSite
  have verifySame : decodedEvents verifyCode hashedA ++
      [instructionObservation (Call.verify.instruction layout) (verifySetup hashedA)] ++ va =
      decodedEvents verifyCode hashedB ++ [instructionObservation (Call.verify.instruction layout) (verifySetup hashedB)] ++ vb := by
    have startPC := hashA.pc.trans ((congrArg (· + 0x80#64) g.pc).trans hashB.pc.symm)
    have startSP := hashA.sp.trans ((congrArg (· - 288#64) g.stack).trans hashB.sp.symm)
    rw [verify_setup_public startPC startSP, verdict]
    change _ ++ [instructionObservation (.bl _) _] ++ _ = _ ++ [instructionObservation (.bl _) _] ++ _
    rw [branch_link_public (s := verifySetup hashedA) (t := verifySetup hashedB)
      (congrArg (· + 16#64) startPC) startSP]
  obtain ⟨x, _, resultA, tailA⟩ := finish entryA vA
  obtain ⟨y, _, resultB, tailB⟩ := finish entryB vB
  have tailSame := exit_public same vA vB tailA tailB
  have first := ((((copyA.path.append setupA).append hashPathA).append verA.path).append tailA.path)
  have second := ((((copyB.path.append setupB).append hashPathB).append verB.path).append tailB.path)
  refine ⟨_, x, y, first, ?_, resultA.continuation, resultB.continuation⟩
  rwa [copySame, hashSetupSame, hashSame, verifySame, tailSame]

theorem public_scheduled {layout : LinkLayout} {s t : State}
    (entryA : CallerEntry layout s) (entryB : CallerEntry layout t)
    (digestA : DigestLinked layout s) (digestB : DigestLinked layout t)
    (verifierA : VerifyLinked layout s) (verifierB : VerifyLinked layout t)
    (returnA : ¬(callScope layout s).protected (s.readReg64 .lr))
    (returnB : ¬(callScope layout t).protected (t.readReg64 .lr))
    (envA : BorrowEnvironment (callScope layout s) (fun _ => True))
    (envB : BorrowEnvironment (callScope layout t) (fun _ => True)) (tickA tickB : Nat) (same : PublicInput s t) :
    ∃ events a b, ScheduledPath (program s.pc layout) envA tickA s events a ∧
      ScheduledPath (program t.pc layout) envB tickB t events b ∧
      a.pc = s.readReg64 .lr ∧ b.pc = t.readReg64 .lr ∧
      (∀ e ∈ events, e.pc ≠ s.readReg64 .lr) ∧ (∀ e ∈ events, e.pc ≠ t.readReg64 .lr) := by
  obtain ⟨full, a, b, rawA, rawB, rawReturnA, rawReturnB⟩ :=
    public_serial entryA entryB digestA digestB verifierA verifierB same
  obtain ⟨serialA, ⟨seenA, pathA, _, grantA⟩, doneA⟩ := entryA.completeBounded digestA verifierA
  obtain ⟨serialB, ⟨seenB, pathB, _, grantB⟩, doneB⟩ := entryB.completeBounded digestB verifierB
  have awayA : ∀ e ∈ seenA, e.pc ≠ s.readReg64 .lr := fun e h found =>
    returnA (found ▸ (grantA e h).1 _ (.inl ⟨0, by decide, by simp⟩))
  have awayB : ∀ e ∈ seenB, e.pc ≠ t.readReg64 .lr := fun e h found =>
    returnB (found ▸ (grantB e h).1 _ (.inl ⟨0, by decide, by simp⟩))
  have firstA := pathA.first_prefix doneA.continuation awayA rawA rawReturnA
  have firstB := pathB.first_prefix doneB.continuation awayB rawB rawReturnB
  have equal : seenA = seenB := firstA.trans ((congrArg
    (fun addr => full.takeWhile (fun event => event.pc != addr)) same.geometry.link).trans firstB.symm)
  obtain ⟨outA, scheduledA, cpuA, _⟩ := pathA.scheduled doneA.live grantA envA tickA s rfl (fun _ _ => rfl)
  obtain ⟨outB, scheduledB, cpuB, _⟩ := pathB.scheduled doneB.live grantB envB tickB t rfl (fun _ _ => rfl)
  exact ⟨seenA, outA, outB, scheduledA, equal.symm ▸ scheduledB,
    (congrArg State.pc cpuA).symm.trans doneA.continuation,
    (congrArg State.pc cpuB).symm.trans doneB.continuation, awayA, equal.symm ▸ awayB⟩

end Discv5.IDVerify.ARM64
