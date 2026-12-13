import ImportedProofs.Secp256k1Verify.X86_64.WrapperPublic

namespace Discv5.Imported.Secp256k1Verify.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Poly1305.X86_64 (loadWord load_word_effect)
open Crypto.Kzg.FrFromDigest.X86_64 (reverse_word)

set_option maxRecDepth 14000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

theorem publish_public {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (dst : s.regs.get .rbx = t.regs.get .rbx)
    (liveS : s.ms = none) (liveT : t.ms = none) : publishTrace s = publishTrace t := by
  have a := publish_effect s liveS
  have b := publish_effect t liveT
  have first (u : Cpu) (live : u.ms = none) :
      parentTrace publish u = [(u.rip, publish.head!, [⟨true, u.regs.get .rbx, 8⟩]),
        (u.rip + 3#64, publish[1]!, [])] := by
    simp [publish, parentTrace, step, Cpu.stopped, live, Cpu.writeOperand, Cpu.setRip, Cpu.getReg,
      Op.lockIllegal, Operand.locked, Ea.addr, Ea.offset, Crypto.P256.PointLoad.X86_64.Image.observes,
      Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, wellFormed2, Operand.isMem]
  have next : (execute publish s).rip = (execute publish t).rip := by rw [a.pc,b.pc,pc]
  have stack : (execute publish s).regs.get .rsp = (execute publish t).regs.get .rsp := by
    rw [a.registers,b.registers,Regs.get_set_ne _ _ _ _ (by decide),Regs.get_set_ne _ _ _ _ (by decide),sp]
  unfold publishTrace
  rw [first s liveS,first t liveT,pc,dst,leave_public next stack a.live b.live]

private def LoadPair (dst base : GPR) (off : Val) (width : Nat) : List Instr :=
  [loadWord dst base off width, ⟨.bswap .q dst, 3⟩]

private theorem load_pair_effect (s : Cpu) (d b : GPR) (off : Val) (width : Nat)
    (running : s.ms = none) : execute (LoadPair d b off width) s =
      {s with
        regs := s.regs.set d (Arm64.rev64 (s.mem.readSize .q (s.regs.get b + off))),
        rip := s.rip + BitVec.ofNat 64 width + 3#64} := by
  simp only [LoadPair,execute,List.foldl_cons,List.foldl_nil]
  rw [load_word_effect _ _ _ _ _ running]
  simp [step, Cpu.stopped, running, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Cpu.getReg, reverse_word,
    Regs.get_set_same, Regs.set_set_same]

private theorem load_pair_trace (s : Cpu) (d b : GPR) (off : Val) (width : Nat)
    (running : s.ms = none) : parentTrace (LoadPair d b off width) s =
      [(s.rip, loadWord d b off width, [⟨false, s.regs.get b + off, 8⟩]),
        (s.rip + BitVec.ofNat 64 width, ⟨.bswap .q d,3⟩,[])] := by
  simp only [LoadPair,parentTrace]
  rw [load_word_effect _ _ _ _ _ running]
  simp [loadWord, Image.observes, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Crypto.ChaCha20.X86_64.fromReg]

private theorem pair_append (a b : List Instr) (s : Cpu) :
    parentTrace (a ++ b) s = parentTrace a s ++ parentTrace b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op rest ih =>
    change _ :: parentTrace (rest ++ b) (step op s) = _ ::
      (parentTrace rest (step op s) ++ parentTrace b (execute rest (step op s)))
    rw [ih]

theorem read_be_public {s t : Cpu} (b : GPR) (off width : Nat)
    (nine : b ≠ .r9) (ten : b ≠ .r10) (eleven : b ≠ .r11)
    (pc : s.rip = t.rip) (base : s.regs.get b = t.regs.get b)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (readBE4 b off width) s = parentTrace (readBE4 b off width) t := by
  change parentTrace (LoadPair .r11 b _ _ ++ (LoadPair .r10 b _ _ ++
      (LoadPair .r9 b _ _ ++ LoadPair .r8 b _ _))) s =
    parentTrace (LoadPair .r11 b _ _ ++ (LoadPair .r10 b _ _ ++
      (LoadPair .r9 b _ _ ++ LoadPair .r8 b _ _))) t
  simp only [pair_append]
  rw [load_pair_effect _ _ _ _ _ liveS, load_pair_effect _ _ _ _ _ liveT]
  rw [load_pair_effect,load_pair_effect,load_pair_effect,load_pair_effect]
  · simp [load_pair_trace,pc,base,Regs.get_set_ne,Ne.symm eleven,Ne.symm ten,Ne.symm nine,liveS,liveT]
  all_goals first | exact liveS | exact liveT

theorem zero_gate_public (rel : Val) {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    parentTrace (testScalar ++ [branchZero rel]) s =
    parentTrace (testScalar ++ [branchZero rel]) t := by
  have a := test_scalar s liveS
  have b := test_scalar t liveT
  have tested := plain_trace (ops := testScalar) pc (a.live.trans liveS) (b.live.trans liveT) (by
    intro i seen
    simp only [testScalar,List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl <;> exact ⟨rfl,rfl,fun _ => ⟨rfl,rfl⟩⟩)
  rw [pair_append,pair_append,tested]
  change _ ++ [((execute testScalar s).rip,branchZero rel,[])] =
    _ ++ [((execute testScalar t).rip,branchZero rel,[])]
  rw [a.pc,b.pc,pc]

theorem SamePublic.read_r {s t u v : Cpu} {a b : Crypto.Baseline.Authority} (same : SamePublic s t)
    (hs : Entry s a) (ht : Entry t b) (one : LiftReturned s u) (two : LiftReturned t v)
    (okS : u.regs.get .rax = 0#64) (okT : v.regs.get .rax = 0#64) :
    rPrefixTrace u = rPrefixTrace v := by
  have pc : u.rip = v.rip := by rw [one.pc,two.pc,same.pc]
  have stepS := dispatch_effect one.pc one.live (hs.near 0x45b (by decide))
  have stepT := dispatch_effect two.pc two.live (ht.near 0x45b (by decide))
  have aligned : (afterDispatch u).rip = (afterDispatch v).rip := by
    unfold afterDispatch
    rw [stepS.pc,stepT.pc,okS,okT,same.pc]
  have clearS := clear_effect (afterDispatch u) stepS.live
  have clearT := clear_effect (afterDispatch v) stepT.live
  have nextPC : (cleared u).rip = (cleared v).rip := by
    unfold cleared
    rw [clearS.2.2.1,clearT.2.2.1,aligned]
  have pointer : (cleared u).regs.get .r14 = (cleared v).regs.get .r14 := by
    unfold cleared
    rw [clearS.1,clearT.1,Regs.get_set_ne _ _ _ _ (by decide),Regs.get_set_ne _ _ _ _ (by decide)]
    unfold afterDispatch
    rw [stepS.regs,stepT.regs,one.savedSignature,two.savedSignature,same.signature]
  unfold rPrefixTrace
  rw [dispatch_public pc one.live two.live,
    read_be_public .r14 0 3 (by decide) (by decide) (by decide) nextPC pointer clearS.2.2.2 clearT.2.2.2]
  change (_ ++ [((afterDispatch u).rip,clearResult,[])]) ++ _ =
    (_ ++ [((afterDispatch v).rip,clearResult,[])]) ++ _
  rw [aligned]

end Discv5.Imported.Secp256k1Verify.X86_64
