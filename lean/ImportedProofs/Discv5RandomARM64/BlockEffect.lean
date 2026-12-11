import ImportedProofs.Discv5RandomARM64.BlockBytes

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported
open Discv5.Reseed.ARM64 (Word linkState)
open Discv5.ARM64.SHA256 (LinkedCall)
open Crypto.Baseline (Region)

set_option maxRecDepth 16384
set_option maxHeartbeats 2400000

def chunkOutput (s : State) : Region := ⟨(output s).base, min (remaining s) 32⟩

theorem chunk_output_valid {s : State} (fit : (output s).Valid) : (chunkOutput s).Valid :=
  Nat.le_trans (Nat.add_le_add_left (Nat.min_le_left ..) _) fit

theorem chunk_output_sub {s : State} {p : Word} (inside : (chunkOutput s).Contains p) :
    (output s).Contains p := by
  change (output s).base.toNat ≤ p.toNat ∧ p.toNat < (output s).base.toNat + min (remaining s) 32 at inside
  change (output s).base.toNat ≤ p.toNat ∧ p.toNat < (output s).base.toNat + remaining s
  have := Nat.min_le_left (remaining s) 32
  omega

theorem copy_input_stable (s : State) (target : Word) :
    returnStable (copyInput s target) = returnStable s := rfl

theorem copy_kept_stable (s : State) : returnStable (Discv5.Copy.ARM64.kept s) = returnStable s := rfl

structure BlockEffect (base : Word) (s out : State) : Prop where
  pc : out.pc = base + 44#64
  live : out.status = .Running
  stack : out.sp = s.sp
  root : out.readReg64 .x19 = s.readReg64 .x19
  x18 : out.readReg64 .x18 = s.readReg64 .x18
  stable : returnStable out = returnStable s
  destination : out.readReg64 .x20 = s.readReg64 .x20 + BitVec.ofNat 64 (min (remaining s) 32)
  remaining : Random.ARM64.remaining out = Random.ARM64.remaining s - min (Random.ARM64.remaining s) 32
  counter : out.mem.read64 (counterAddress s) = s.mem.read64 (counterAddress s) + 1#64
  key : keyBytes out = keyBytes s
  copied : ∀ i < min (Random.ARM64.remaining s) 32,
    out.mem.read8 ((output s).base + BitVec.ofNat 64 i) =
      (Reference.outputByte (keyBytes s) (s.mem.read64 (counterAddress s)) i).toBitVec
  untouched : ∀ p, ¬ (scratch s).Contains p → ¬ (counterRegion s).Contains p →
    ¬ (chunkOutput s).Contains p → out.mem.cells p = s.mem.cells p
  readable : ∀ p, ¬ (chunkOutput s).Contains p → s.mem.canRead p 1 = true →
    out.mem.canRead p 1 = true
  permissions : ∀ p, out.mem.perm p = s.mem.perm p

theorem block_effect {base sha copy : Word} {calls : BranchWords} {s out : State} {fpcr : BitVec 32}
    {digestTrace : List InstructionObservation} {events : List Discv5.Copy.ARM64.Observation}
    (body : BodyAuthority base sha copy calls s)
    (run : Iteration base sha copy calls s out (message s) fpcr digestTrace events) :
    BlockEffect base s out := by
  let stage := afterGuard s
  have body' := body_after_guard body
  let key := body_key_access body'
  let counter := body_counter_access body'
  obtain ⟨dig, dst, called, ready, copied, rfl⟩ := run.child
  have shaRegs := sha_registers key called
  have copyRegs := copy_input_registers dig copy
  have abi := (_root_.ARM64.discv5_copy.equal.abi _ _ _ ready copied).2
  have sameOut : output dig = output s := by
    simp only [output,remaining,shaRegs.remaining,shaRegs.destination]
    rfl
  have sameAmount : remaining dig = remaining s := congrArg Region.bytes sameOut
  have fixed (p : Word) (outside : ¬ (chunkOutput s).Contains p) : dst.mem.cells p = dig.mem.cells p := by
    apply copy_outside_chunk ready copied
    intro touch
    obtain ⟨i,hi,rfl⟩ := touch
    apply outside
    rw [sameAmount] at hi
    have hit := caller_region_contains_offset (chunkOutput s) (chunk_output_valid body.outputValid) i hi
    rw [shaRegs.destination]
    exact hit
  have root : dst.readReg64 .x19 = (copyInput dig copy).readReg64 .x19 := by
    have eq := congrArg (·.readReg64 .x19) abi
    exact eq
  have amount : dst.readReg64 .x21 = (copyInput dig copy).readReg64 .x21 := by
    have eq := congrArg (·.readReg64 .x21) abi
    exact eq
  have ptr := (_root_.ARM64.discv5_copy.equal.reference _ _ _ ready copied).1
  unfold Discv5.Copy.ARM64.destination at ptr
  rw [copyRegs.destination,copyRegs.length,sameAmount,shaRegs.destination] at ptr
  have spt := congrArg State.sp abi
  change dst.sp = (copyInput dig copy).sp at spt
  have untouched (p : Word) (hs : ¬ (scratch s).Contains p) (hc : ¬ (counterRegion s).Contains p)
      (ho : ¬ (chunkOutput s).Contains p) : dst.mem.cells p = s.mem.cells p := by
    rw [fixed p ho]
    exact sha_preserves_cell key counter body'.child called p hs hc
  have x18 : (resumeLoop base dst).readReg64 .x18 = s.readReg64 .x18 := by
    have chain := congrArg (·.readReg64 .x18) abi
    have kept : (resumeLoop base dst).readReg64 .x18 = dst.readReg64 .x18 := by
      simp (config := {decide := true}) [resumeLoop,Reg.x18,Reg.x20]
    have args : (copyInput dig copy).readReg64 .x18 = dig.readReg64 .x18 := by
      simp (config := {decide := true}) [copyInput, linkState, copyArgs, selected, compared,
        Reg.x2, Reg.x0, Reg.x1, Reg.x18, Reg.x21, Reg.x30]
    have shaKept := called.abi.x18_to_x30 (18 : Fin 31) (by decide)
    have entryKept : (shaInput s sha).readReg64 .x18 = s.readReg64 .x18 := by
      have same := (key_staged _ key).x18
      simpa (config := {decide := true}) [shaInput,linkState,prepared,shaArguments,counterUpdate,
        Reg.x18,Reg.x0,Reg.x1,Reg.x9,Reg.x30] using same
    exact kept.trans (chain.trans (args.trans (shaKept.trans entryKept)))
  have stable : returnStable (resumeLoop base dst) = returnStable s := by
    have loaded := (body_preparation_images body' key counter).2
    have observed := child_trace (base := base) (calls := calls) key counter body'.child body'.live loaded called
    have globals := fetched_preserves_global observed
    have preserved := stable_of_fields globals called.abi.vectors called.abi.fpsr called.abi.threadPointer
      (called.running.trans (((prepared_registers stage key).status).trans body.live).symm)
    have copyKept := congrArg returnStable abi
    rw [copy_kept_stable,copy_kept_stable,copy_input_stable] at copyKept
    have last : returnStable (resumeLoop base dst) = returnStable dst := rfl
    have initial : returnStable (shaInput s sha) = returnStable s := by
      have h := (prepared_registers stage key).stable
      exact h
    exact last.trans (copyKept.trans (preserved.trans initial))
  refine ⟨rfl,copied.2.2,spt.trans (copyRegs.stack.trans shaRegs.stack),?_,x18,stable,ptr,?_,?_,?_,?_,untouched,?_,?_⟩
  · have kept : (resumeLoop base dst).readReg64 .x19 = dst.readReg64 .x19 := by
      simp (config := {decide := true}) [resumeLoop,Reg.x19,Reg.x20]
    exact kept.trans (root.trans (copyRegs.root.trans shaRegs.root))
  · have rest : remaining (resumeLoop base dst) = remaining (copyInput dig copy) := by
      unfold remaining
      rw [← amount]
      have kept : (resumeLoop base dst).readReg64 .x21 = dst.readReg64 .x21 := by
        simp (config := {decide := true}) [resumeLoop,Reg.x21,Reg.x20]
      exact congrArg BitVec.toNat kept
    rw [rest,clamp_reduces,sameAmount]
  · apply read64_from_bytes
    intro k
    have inside := caller_region_contains_offset (counterRegion s) body.child.validCounter k.val k.isLt
    have notOut : ¬ (chunkOutput s).Contains (counterAddress s + BitVec.ofNat 64 k.val) :=
      fun h => body.outputCounter _ ⟨chunk_output_sub h,inside⟩
    have preserved := fixed (counterAddress s + BitVec.ofNat 64 k.val) notOut
    change dst.mem.read8 (counterAddress s + BitVec.ofNat 64 k.val) = _
    rw [show dst.mem.read8 (counterAddress s + BitVec.ofNat 64 k.val) =
      dig.mem.read8 (counterAddress s + BitVec.ofNat 64 k.val) from by unfold Memory.read8; rw [preserved]]
    exact sha_counter_byte key counter body'.child called k
  · have gp : (resumeLoop base dst).readReg64 .x19 = s.readReg64 .x19 := by
      have kept : (resumeLoop base dst).readReg64 .x19 = dst.readReg64 .x19 := by
        simp (config := {decide := true}) [resumeLoop,Reg.x19,Reg.x20]
      exact kept.trans (root.trans (copyRegs.root.trans shaRegs.root))
    have kp : keyAddress (resumeLoop base dst) = keyAddress s := by simp only [keyAddress,gp]
    funext i
    unfold keyBytes
    rw [kp]
    have hit := caller_region_contains_offset (⟨keyAddress s,32⟩ : Region) (key_region_valid body) i.val i.isLt
    have p := untouched (keyAddress s + BitVec.ofNat 64 i.val)
      (fun h => body.scratchKey _ ⟨h,hit⟩)
      (fun h => by
        have rootValid := body.rootValid
        change (s.readReg64 .x19).toNat + 152 ≤ 2^64 at rootValid
        change (keyAddress s).toNat ≤ (keyAddress s + BitVec.ofNat 64 i.val).toNat ∧
          (keyAddress s + BitVec.ofNat 64 i.val).toNat < (keyAddress s).toNat + 32 at hit
        change (counterAddress s).toNat ≤ (keyAddress s + BitVec.ofNat 64 i.val).toNat ∧
          (keyAddress s + BitVec.ofNat 64 i.val).toNat < (counterAddress s).toNat + 8 at h
        have kAddress : (keyAddress s).toNat = (s.readReg64 .x19).toNat + 112 := by
          unfold keyAddress
          rw [BitVec.toNat_add, show (112#64 : Word).toNat = 112 from rfl, Nat.mod_eq_of_lt (by omega)]
        have cAddress : (counterAddress s).toNat = (s.readReg64 .x19).toNat + 144 := by
          unfold counterAddress
          rw [BitVec.toNat_add, show (144#64 : Word).toNat = 144 from rfl, Nat.mod_eq_of_lt (by omega)]
        omega)
      (fun h => body.outputKey _ ⟨chunk_output_sub h,hit⟩)
    change dst.mem.read8 _ = _
    unfold Memory.read8
    rw [p]
  · intro i within
    exact copied_digest_byte key called ready copied i within

  · intro p hp read
    have loaded := (body_preparation_images body' key counter).2
    have observed := child_trace (base := base) (calls := calls) key counter body'.child body'.live loaded called
    change dst.mem.canRead p 1 = true
    have eq : dst.mem.canRead p 1 = dig.mem.canRead p 1 :=
      canRead_cells_eq _ _ p 1 (by
        intro j jlt
        have z : j = 0 := by omega
        subst j
        simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using fixed p hp)
    rw [eq]
    exact fetched_preserves_reads observed p (prepared_read stage key counter p read)
  · intro p
    have loaded := (body_preparation_images body' key counter).2
    have observed := child_trace (base := base) (calls := calls) key counter body'.child body'.live loaded called
    have perms := (_root_.ARM64.discv5_copy.equal.memorySafety _ _ _ ready copied).2.2 p
    change dst.mem.perm p = s.mem.perm p
    rw [perms,copyRegs.mem,fetched_preserves_permissions observed p]
    change (prepared stage).mem.perm p = s.mem.perm p
    rw [prepared_mem stage key counter]
    simp [Memory.write64, Discv5.Reseed.ARM64.writeWords_perm]
    rfl

end Discv5.Random.ARM64
