import ImportedProofs.Discv5RandomARM64.EntryObservation

namespace Discv5.Random.ARM64
open Arm64 Crypto.ARM64.Imported Crypto.Baseline
open Discv5.Reseed.ARM64 (Word observeDecoded observed_decoded observe_appended observed_pair
  headerTrace linear observation pairAccess writeHeaderField copyPair writeWords_canRead writeWords_canWrite
  run_decoded_append)

set_option maxRecDepth 16384
set_option maxHeartbeats 3200000

private theorem observed_header (s : State) (key : KeyAccess s) :
    observeDecoded (writeHeaderField 64 0 ++ writeHeaderField 24 8 ++ writeHeaderField 40 16) s =
    headerTrace s.pc s.sp := by
  have w0 : s.mem.canWrite s.sp 8 = true := by simpa using key.write 0
  have w1 : s.mem.canWrite (s.sp + 8#64) 8 = true := key.write 1
  have w2 : s.mem.canWrite (s.sp + 16#64) 8 = true := key.write 2
  have mask : (s.sp &&& 15#64) == 0#64 := key.aligned
  simp (config := { decide := true }) [writeHeaderField, observeDecoded, instructionObservation,
    dataAccesses, observation, linear, headerTrace, execInstWithSvc, execMoveWide, execStr,
    State.writeReg, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Memory.writeSized, State.spAligned, mask, w0, w1, w2, BitVec.add_assoc]

private theorem Staged.pair_observations {s t : State} {n : Nat}
    (stage : Staged s t n) (access : KeyAccess s) (min : 3 ≤ n) (max : n + 2 ≤ 7)
    (off : Word) (first : t.readReg64 .x19 + off = sourceWordAddress s n)
    (second : t.readReg64 .x19 + off + 8#64 = sourceWordAddress s (n + 1)) :
    let pc := s.pc + BitVec.ofNat 64 (4 * (n + 3))
    observeDecoded (Discv5.Reseed.ARM64.copyPair 19 off (BitVec.ofNat 64 (8 * n))) t =
      [linear pc s.sp (pairAccess false (sourceWordAddress s n)),
        linear (pc + 4#64) s.sp (pairAccess true (s.sp + BitVec.ofNat 64 (8 * n)))] := by
  have aligned : t.spAligned = true := by
    change ((t.sp &&& 15#64) == 0#64) = true
    rw [stage.stack]
    exact access.aligned
  have r0 : t.mem.canRead (sourceWordAddress s n) 8 = true := by
    rw [stage.mem]
    exact writeWords_canRead _ _ _ _ _ _ (access.read n min (by omega))
  have r1 : t.mem.canRead (sourceWordAddress s (n + 1)) 8 = true := by
    rw [stage.mem]
    exact writeWords_canRead _ _ _ _ _ _ (access.read (n + 1) (by omega) (by omega))
  have w0 : t.mem.canWrite (t.sp + BitVec.ofNat 64 (8 * n)) 8 = true := by
    rw [stage.mem, writeWords_canWrite, stage.stack]
    exact access.write ⟨n, by omega⟩
  have step : BitVec.ofNat 64 (8 * n) + 8#64 = BitVec.ofNat 64 (8 * (n + 1)) := by
    rw [Nat.mul_succ, BitVec.ofNat_add]
  have w1 : t.mem.canWrite (t.sp + BitVec.ofNat 64 (8 * n) + 8#64) 8 = true := by
    rw [BitVec.add_assoc, step, stage.mem, writeWords_canWrite, stage.stack]
    exact access.write ⟨n + 1, by omega⟩
  rw [observed_pair _ 19 _ _ aligned (first ▸ r0) (second ▸ r1) w0 w1]
  change t.readReg64 (.gpr 19) + off = _ at first
  rw [first, stage.pc, stage.stack]

private theorem observed_counter (s : State) (aligned : s.spAligned = true)
    (read : s.mem.canRead (counterAddress s) 8 = true)
    (stash : s.mem.canWrite (privateCounter s) 8 = true)
    (update : (s.mem.write64 (privateCounter s) (s.mem.read64 (counterAddress s))).canWrite
      (counterAddress s) 8 = true) :
    observeDecoded advanceCounterCode s =
      [linear s.pc s.sp [⟨false,counterAddress s,8⟩],
       linear (s.pc + 4#64) s.sp [⟨true,privateCounter s,8⟩],
       linear (s.pc + 8#64) s.sp,
       linear (s.pc + 12#64) s.sp [⟨true,counterAddress s,8⟩]] := by
  simp (config := {decide := true}) [counterAddress, privateCounter, State.readReg64, RegFile.read] at read stash update
  simp only [State.spAligned, beq_iff_eq] at aligned
  simp (config := {decide := true}) [advanceCounterCode, observeDecoded, instructionObservation,
    dataAccesses, linear, observation, execInstWithSvc, execLdr, execStr, execAddSubImm,
    evalAddSub, addWithCarry64_add, State.readReg, State.writeReg, checkAddrSPAligned,
    checkRegSPAligned, State.spAligned, AddrMode.baseReg, evalAddrMode, MemWidth.bytes,
    Memory.readSized, Memory.writeSized, privateCounter, counterAddress, aligned, read, stash, update,
    State.setMem, State.advancePC, State.writeReg64, State.readReg64, RegFile.write,
    RegFile.read, BitVec.add_assoc]

private theorem observed_sha_arguments (s : State) :
    observeDecoded shaArgumentsCode s = [linear s.pc s.sp, linear (s.pc + 4#64) s.sp] := by
  simp (config := { decide := true }) [shaArgumentsCode, observeDecoded, instructionObservation,
    observation, linear, dataAccesses, execInstWithSvc, execAddSubImm, State.readReg,
    State.writeReg, evalAddSub, addWithCarry64_add, Reg.x0, Reg.x1]

def prepareObservations (pc sp root : Word) : List InstructionObservation :=
  headerTrace pc sp ++
    [linear (pc + 24#64) sp (pairAccess false (root + 112#64)),
     linear (pc + 28#64) sp (pairAccess true (sp + 24#64)),
     linear (pc + 32#64) sp (pairAccess false (root + 128#64)),
     linear (pc + 36#64) sp (pairAccess true (sp + 40#64)),
     linear (pc + 40#64) sp [⟨false,root + 144#64,8⟩],
     linear (pc + 44#64) sp [⟨true,sp + 56#64,8⟩],
     linear (pc + 48#64) sp,
     linear (pc + 52#64) sp [⟨true,root + 144#64,8⟩],
     linear (pc + 56#64) sp,
     linear (pc + 60#64) sp]

theorem prepare_words_observed (calls : BranchWords) (s : State) (key : KeyAccess s)
    (counter : CounterAccess s) :
    runWordsObserved (prepare calls) s = some (prepared s,prepareObservations s.pc s.sp (s.readReg64 .x19)) := by
  have header : runDecoded (writeHeaderField 64 0 ++ writeHeaderField 24 8 ++ writeHeaderField 40 16) s =
      withHeader s := run_header s key.aligned (by simpa using key.write 0) (key.write 1) (key.write 2)
  let t := withHeader s
  have h0 : Staged s t 3 := staged_header s
  have first0 : t.readReg64 .x19 + 112#64 = sourceWordAddress s 3 := by rw [h0.keyPtr]; rfl
  have first1 : t.readReg64 .x19 + 112#64 + 8#64 = sourceWordAddress s 4 := by
    rw [h0.keyPtr,BitVec.add_assoc]; rfl
  let u := runDecoded (copyPair 19 112 24) t
  have h1 : Staged s u 5 := h0.copyPair key (by decide) (by decide) 19 112 first0 first1
  have second0 : u.readReg64 .x19 + 128#64 = sourceWordAddress s 5 := by rw [h1.keyPtr]; rfl
  have second1 : u.readReg64 .x19 + 128#64 + 8#64 = sourceWordAddress s 6 := by
    rw [h1.keyPtr,BitVec.add_assoc]; rfl
  have pair1 := h0.pair_observations key (by decide) (by decide) 112 first0 first1
  have pair2 := h1.pair_observations key (by decide) (by decide) 128 second0 second1
  have keyState : runDecoded (copyPair 19 128 40) u = withKey s := by
    simp only [withKey,run_decoded_append,u,t]
  have staged := key_staged s key
  have address : counterAddress (withKey s) = counterAddress s := by
    simp only [counterAddress, staged.keyPtr]
  have stash : privateCounter (withKey s) = privateCounter s := by
    simp only [privateCounter, staged.stack]
  have aligned : (withKey s).spAligned = true := by
    change (((withKey s).sp &&& 15#64) == 0#64) = true
    rw [staged.stack]
    exact key.aligned
  have ctr := observed_counter (withKey s) aligned
    (by rw [address, staged.mem]; exact writeWords_canRead _ _ _ _ _ _ counter.read)
    (by simpa only [stash, staged.mem, writeWords_canWrite] using counter.stash)
    (by simpa only [address, staged.mem, canWrite_write64, writeWords_canWrite] using counter.write)
  have counterPC : (counterUpdate (withKey s)).pc = s.pc + 56#64 := by
    change (withKey s).pc + 16#64 = _
    rw [staged.pc,BitVec.add_assoc]
    rfl
  have counterSP : (counterUpdate (withKey s)).sp = s.sp := staged.stack
  rw [observed_decoded _ prepareCode _ (prepare_decode calls)]
  have grouping : prepareCode = (writeHeaderField 64 0 ++ writeHeaderField 24 8 ++ writeHeaderField 40 16) ++
      (copyPair 19 112 24 ++ (copyPair 19 128 40 ++ (advanceCounterCode ++ shaArgumentsCode))) := by
    simp only [prepareCode,List.append_assoc]
  rw [grouping,run_decoded_append,header,run_decoded_append,
    show runDecoded (copyPair 19 112 24) (withHeader s) = u from rfl,run_decoded_append,keyState,
    run_decoded_append,staged_counter s key counter,sha_arguments_run]
  rw [observe_appended,header,observed_header s key,observe_appended,
    show runDecoded (copyPair 19 112 24) (withHeader s) = u from rfl,observe_appended,keyState,
    observe_appended,staged_counter s key counter,observed_sha_arguments,counterPC,counterSP]
  rw [show observeDecoded (copyPair 19 112 24) (withHeader s) = _ from pair1,
    show observeDecoded (copyPair 19 128 40) u = _ from pair2, ctr,
    staged.pc,staged.stack,address,stash]
  simp only [prepared,prepareObservations,counterAddress,privateCounter,sourceWordAddress,
    BitVec.add_assoc,List.cons_append,List.nil_append]
  rfl

theorem prepare_exact_trace {base : Word} {calls : BranchWords} {s : State}
    (pc : s.pc = base + 48#64) (running : s.status = .Running) (key : KeyAccess s)
    (counter : CounterAccess s) (loaded : (program base calls).CodeLoaded s.mem) :
    Trace (program base calls) s (prepareObservations s.pc s.sp (s.readReg64 .x19)) (prepared s) := by
  have sequential : SequentialWords (prepare calls) := by
    rw [show prepare calls = prepare ⟨0,0⟩ from rfl]
    apply sequentialWords_of_all
    decide +kernel
  exact linear_trace base calls (prepare calls) s (prepared s) _ 12 sequential
    (show 12+16 ≤ 46 by decide) (segment_identity calls 12 16) pc loaded
    (prepare_words_observed calls s key counter) ((prepared_registers s key).status.trans running)

theorem prepare_observation_bounds {base sp root : Word} {borrowed : BorrowScope}
    (wrapper : ∀ p, (wrapperImage base).Contains p → borrowed.protected p)
    (valid : (wrapperImage base).Valid)
    (key : ∀ n < 32, borrowed.protected (root + 112#64 + BitVec.ofNat 64 n))
    (stack : ∀ n < 64, borrowed.exclusive (sp + BitVec.ofNat 64 n))
    (counter : ∀ n < 8, borrowed.exclusive (root + 144#64 + BitVec.ofNat 64 n))
    {e : InstructionObservation}
    (member : e ∈ prepareObservations (base + 48#64) sp root) :
    CallAccess borrowed (observedAccessEvent e) := by
  have fetchAt (n : Nat) (hn : n + 4 ≤ 184) (atPC : e.pc = base + BitVec.ofNat 64 n) :
      ∀ i, i < 4 → borrowed.protected (e.pc + BitVec.ofNat 64 i) := by
    intro i hi
    rw [atPC, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact wrapper _ (caller_region_contains_offset (wrapperImage base) valid (n+i) (by
      change n+i < 184
      omega))
  have stackAt (n i : Nat) (nfit : n+8 ≤ 64) (ifit : i < 8) :
      borrowed.exclusive (sp + BitVec.ofNat 64 n + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact stack (n+i) (by omega)
  have keyAt (n i : Nat) (nfit : n+8 ≤ 32) (ifit : i < 8) :
      borrowed.protected (root + 112#64 + BitVec.ofNat 64 n + BitVec.ofNat 64 i) := by
    rw [BitVec.add_assoc (root + 112#64), ← BitVec.ofNat_add]
    exact key (n+i) (by omega)
  simp only [prepareObservations,headerTrace,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at member
  apply observation_scope
  · rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply fetchAt 48 (by decide); simp [linear,observation,BitVec.add_assoc]
    · apply fetchAt 52 (by decide); simp [linear,observation,BitVec.add_assoc]
    · apply fetchAt 56 (by decide); simp [linear,observation,BitVec.add_assoc]
    · apply fetchAt 60 (by decide); simp [linear,observation,BitVec.add_assoc]
    · apply fetchAt 64 (by decide); simp [linear,observation,BitVec.add_assoc]
    · apply fetchAt 68 (by decide); simp [linear,observation,BitVec.add_assoc]
    · apply fetchAt 72 (by decide); simp [linear,observation,BitVec.add_assoc]
    · apply fetchAt 76 (by decide); simp [linear,observation,BitVec.add_assoc]
    · apply fetchAt 80 (by decide); simp [linear,observation,BitVec.add_assoc]
    · apply fetchAt 84 (by decide); simp [linear,observation,BitVec.add_assoc]
    · apply fetchAt 88 (by decide); simp [linear,observation,BitVec.add_assoc]
    · apply fetchAt 92 (by decide); simp [linear,observation,BitVec.add_assoc]
    · apply fetchAt 96 (by decide); simp [linear,observation,BitVec.add_assoc]
    · apply fetchAt 100 (by decide); simp [linear,observation,BitVec.add_assoc]
    · apply fetchAt 104 (by decide); simp [linear,observation,BitVec.add_assoc]
    · apply fetchAt 108 (by decide); simp [linear,observation,BitVec.add_assoc]

  · intro a ha i hi
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [linear,observation,pairAccess,List.mem_cons,List.not_mem_nil,or_false] at ha
    all_goals rcases ha with rfl|rfl
    all_goals change i < 8 at hi
    · have zero : BitVec.ofNat 64 0 = 0#64 := rfl
      simpa only [zero, BitVec.add_zero] using stackAt 0 i (by decide) hi
    · exact stackAt 8 i (by decide) hi
    · exact stackAt 16 i (by decide) hi
    · have zero : BitVec.ofNat 64 0 = 0#64 := rfl
      simpa only [zero, BitVec.add_zero] using keyAt 0 i (by decide) hi
    · exact keyAt 8 i (by decide) hi
    · exact stackAt 24 i (by decide) hi
    · change borrowed.exclusive (sp + 24#64 + 8#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc sp 24#64 8#64]
      exact stackAt 32 i (by decide) hi
    · change borrowed.protected (root + 128#64 + BitVec.ofNat 64 i)
      rw [← show root + 112#64 + 16#64 = root + 128#64 by simp [BitVec.add_assoc]]
      exact keyAt 16 i (by decide) hi
    · change borrowed.protected (root + 128#64 + 8#64 + BitVec.ofNat 64 i)
      rw [← show root + 112#64 + 24#64 = root + 128#64 + 8#64 by simp [BitVec.add_assoc]]
      exact keyAt 24 i (by decide) hi
    · exact stackAt 40 i (by decide) hi
    · change borrowed.exclusive (sp + 40#64 + 8#64 + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc sp 40#64 8#64]
      exact stackAt 48 i (by decide) hi
    · exact .inr (counter i hi)
    · exact stackAt 56 i (by decide) hi
    · exact counter i hi

end Discv5.Random.ARM64
