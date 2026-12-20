import ImportedProofs.Secp256k1Sign.PublicHashARM64

namespace Discv5.IDSign.ARM64
open Discv5.IDVerify.ARM64 (hash_setup_public branch_link_public hashSetup hashCode FetchedTrace)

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
    left.link.trans ((congrArg (· + 0x7c#64) same.pc).trans right.link.symm)⟩

theorem sign_public {layout : LinkLayout} {s t a b : State}
    (g : PublicGeometry s t) (left : Hashed s a) (right : Hashed t b) :
    signTrace layout a = signTrace layout b := by
  have pc := left.pc.trans ((congrArg (· + 0x7c#64) g.pc).trans right.pc.symm)
  have sp := left.sp.trans ((congrArg (· - 288#64) g.stack).trans right.sp.symm)
  rw [signTrace,signTrace,sign_setup_public pc sp]
  change _ ++ [instructionObservation (.bl _) _] = _ ++ [instructionObservation (.bl _) _]
  rw [branch_link_public (s := signSetup a) (t := signSetup b)
    (congrArg (· + 4#64 + 4#64 + 4#64) pc) sp]

set_option maxHeartbeats 7500000 in
theorem public_prefix {layout : LinkLayout} {s t : State}
    (entryA : CallerEntry layout s) (entryB : CallerEntry layout t)
    (digestA : DigestLinked layout s) (digestB : DigestLinked layout t) (g : PublicGeometry s t) :
    ∃ events x y,
      FetchedTrace (program s.pc layout) s events x ∧ FetchedTrace (program t.pc layout) t events y ∧
      x.pc = signAddress s.pc layout ∧ y.pc = signAddress t.pc layout := by
  obtain ⟨payloadA, _, bodyA, pcA, bytesA, _, _, _, _, _, _, _, copyA⟩ := entryA.copyPayload
  obtain ⟨payloadB, _, bodyB, pcB, bytesB, _, _, _, _, _, _, _, copyB⟩ := entryB.copyPayload
  have copySame := copyA.public entryA entryB g copyB
  obtain ⟨_, regsA, childA, setupA⟩ := prepareHash entryA bodyA pcA
  obtain ⟨_, regsB, childB, setupB⟩ := prepareHash entryB bodyB pcB
  have hashSetupSame : decodedEvents hashCode payloadA ++
      [instructionObservation (Call.digest.instruction layout) (hashSetup payloadA)] =
      decodedEvents hashCode payloadB ++ [instructionObservation (Call.digest.instruction layout) (hashSetup payloadB)] := by
    have startPC := pcA.trans ((congrArg (· + 0x68#64) g.pc).trans pcB.symm)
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
  have first := ((copyA.path.append setupA).append hashPathA).append (hashA.issued entryA).2
  have second := ((copyB.path.append setupB).append hashPathB).append (hashB.issued entryB).2
  refine ⟨_, _, _, first, ?_, (dispatch layout s.pc hashedA hashA.pc).pc,
    (dispatch layout t.pc hashedB hashB.pc).pc⟩
  rwa [copySame, hashSetupSame, hashSame, sign_public g hashA hashB]

/-- The first return trace is the prefix of any physical execution ending at the same continuation. -/
theorem first_prefix {base link : BitVec 64} {layout : LinkLayout}
    {s t u : State} {a b : List InstructionObservation}
    (left : FetchedTrace (program base layout) s a t) (atLeft : t.pc = link)
    (first : ∀ event ∈ a, event.pc ≠ link)
    (right : FetchedTrace (program base layout) s b u) (atRight : u.pc = link) :
    a = b.takeWhile (fun event => event.pc != link) := by
  induction left generalizing u b with
  | nil =>
    cases right with
    | nil => rfl
    | cons =>
      simp [List.takeWhile, instructionObservation, atLeft]
  | @cons start finish op rest allowed live code tail ih =>
    have away : start.pc ≠ link := first _ List.mem_cons_self
    cases right with
    | nil => exact (away atRight).elim
    | @cons _ _ other trace' _ _ code' tail' =>
      cases Option.some.inj (code.symm.trans code')
      have same := ih atLeft (fun e h => first e (List.mem_cons_of_mem _ h)) tail' atRight
      simp only [List.takeWhile, show ((instructionObservation op start).pc != link) = true from
        bne_iff_ne.mpr away]
      exact congrArg (List.cons _) same

end Discv5.IDSign.ARM64
