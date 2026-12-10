import Proofs.Discv5SetEndpointX86_64SecondSetup
import Proofs.Discv5BucketX86_64Execute

namespace Discv5.SetEndpoint.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 7000
set_option maxHeartbeats 900000
set_option Elab.async false

def restoreSite (n : Nat) : Site := ⟨(53+n)%60,Nat.mod_lt _ (by decide)⟩

def restoreAddress (initial : Cpu) (popped : Nat) : Address :=
  initial.regs.rsp - BitVec.ofNat 64 (8*(6-popped))

def restoreReg (popped : Nat) : GPR := saves[5-popped]!

def restoreEvent (initial : Cpu) (n : Nat) : Event :=
  .caller ⟨sitePC initial.rip (restoreSite n),(instructionAt (restoreSite n)).len,
    some (restoreAddress initial n,8),none⟩

def restoreTrace (initial : Cpu) : Nat → List Event
  | 0 => []
  | n+1 => restoreTrace initial n ++ [restoreEvent initial n]

def restored (initial first : Cpu) : Nat → Cpu
  | 0 => first
  | n+1 =>
    let u := restored initial first n
    let regs := (u.regs.set .rsp (restoreAddress initial (n+1))).set (restoreReg n)
      (initial.regs.get (restoreReg n))
    {u with regs, rip := sitePC initial.rip (restoreSite (n+1))}

private theorem restored_live (initial first : Cpu) (n : Nat) :
    (restored initial first n).ms = first.ms := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

structure RestoreCursor (initial : Cpu) (n : Nat) (s : Cpu) : Prop where
  cursor : Cursor initial.rip (restoreSite n) s
  sp : s.regs.rsp = restoreAddress initial n
  privateWords : ∀ i < 6, s.mem.readN (saveAddress initial i) 8 = initial.regs.get saves[i]!
  returnWord : s.mem.readSize .q initial.regs.rsp = continuation initial

private theorem pop_opcode (n : Nat) (fit : n<6) :
    instructionAt (restoreSite n) = ⟨.pop .q (.reg (restoreReg n)),(instructionAt (restoreSite n)).len⟩ :=
  (show ∀ k : Fin 6, instructionAt (restoreSite k.val) = ⟨.pop .q (.reg (restoreReg k.val)),
    (instructionAt (restoreSite k.val)).len⟩ from by decide +kernel) ⟨n,fit⟩

private theorem pop_edge (n : Nat) (fit : n<6) :
    BitVec.ofNat 64 offsets[(restoreSite n).val]! + BitVec.ofNat 64 (instructionAt (restoreSite n)).len =
      BitVec.ofNat 64 offsets[(restoreSite (n+1)).val]! :=
 (show ∀ k : Fin 6, BitVec.ofNat 64 offsets[(restoreSite k.val).val]! +
    BitVec.ofNat 64 (instructionAt (restoreSite k.val)).len =
    BitVec.ofNat 64 offsets[(restoreSite (k.val+1)).val]! from by decide +kernel) ⟨n,fit⟩

private theorem pop_rsp (n : Nat) (fit : n<6) (s : Cpu) :
    restoreAddress s n + 8#64 = restoreAddress s (n+1) := by
  have next : 8*(6-n) = 8*(6-(n+1))+8 := by omega
  unfold restoreAddress
  rw [next,BitVec.ofNat_add,← BitVec.sub_sub,BitVec.sub_add_cancel]

theorem pop_at {g : Grants} {initial first : Cpu} (entry : Entry g initial) {n : Nat} (fit : n<6)
    (ready : RestoreCursor initial n (restored initial first n)) :
    Replay g initial.rip (continuation initial) (restored initial first n) [restoreEvent initial n]
      (restored initial first (n+1)) ∧ RestoreCursor initial (n+1) (restored initial first (n+1)) := by
  let s := restored initial first n
  have noSP : GPR.rsp ≠ restoreReg n :=
    (show ∀ k : Fin 6, GPR.rsp ≠ restoreReg k.val from by decide +kernel) ⟨n,fit⟩
  have slot : restoreAddress initial n = saveAddress initial (5-n) := by
    unfold restoreAddress saveAddress
    rw [show 6-n=5-n+1 by omega]
  have value : s.mem.readSize .q (restoreAddress initial n) = initial.regs.get (restoreReg n) := by
    rw [slot]
    exact ready.privateWords _ (by omega)
  have effect : step (instructionAt (restoreSite n)) s = restored initial first (n+1) := by
    rw [pop_opcode n fit, step_pop_reg .q (restoreReg n) ready.cursor.live noSP, ready.cursor.pc,
      site_add _ _ _ _ (pop_edge n fit)]
    simp only [Regs.get,Size.bytes,Value.writeView_q]
    change _ = restored initial first (n+1)
    have sp : s.regs.rsp = restoreAddress initial n := ready.sp
    rw [sp,value]
    have next : restoreAddress initial n + 8#64 = restoreAddress initial (n+1) := pop_rsp n fit initial
    rw [next]
    rfl
  have obs : observe s (instructionAt (restoreSite n)) =
      ⟨sitePC initial.rip (restoreSite n),(instructionAt (restoreSite n)).len,some (restoreAddress initial n,8),none⟩ := by
    rw [pop_opcode n fit]
    change (⟨s.rip,(instructionAt (restoreSite n)).len,some (s.regs.rsp,8),none⟩ : Access) = _
    rw [ready.cursor.pc,ready.sp]
  refine ⟨retire_at entry ready.cursor effect obs, ⟨ready.cursor.loaded,ready.cursor.live,rfl⟩,?_,
    ready.privateWords,ready.returnWord⟩
  change ((s.regs.set .rsp (restoreAddress initial (n+1))).set (restoreReg n) (initial.regs.get (restoreReg n))).rsp = _
  change (((s.regs.set .rsp (restoreAddress initial (n+1))).set (restoreReg n)
    (initial.regs.get (restoreReg n))).get .rsp) = _
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm noSP),Regs.get_set_same]

theorem pop_all {g : Grants} {initial first : Cpu} (entry : Entry g initial)
    (ready : RestoreCursor initial 0 first) (n : Nat) (bound : n≤6) :
    Replay g initial.rip (continuation initial) first (restoreTrace initial n) (restored initial first n) ∧
      RestoreCursor initial n (restored initial first n) := by
  induction n with
  | zero => exact ⟨.done _,ready⟩
  | succ n ih =>
    obtain ⟨before,current⟩ := ih (by omega)
    obtain ⟨popped,next⟩ := pop_at entry (by omega) current
    exact ⟨before.append popped,next⟩

def finishTrace (initial : Cpu) : List Event :=
  [marked initial.rip 52] ++ restoreTrace initial 6 ++
    [.caller ⟨sitePC initial.rip 59,1,some (initial.regs.rsp,8),none⟩]

def finishReserve (initial s : Cpu) : Cpu :=
  {s with rip := sitePC initial.rip 53, regs := s.regs.set .rsp (s.regs.rsp + 24#64), flags := Flags.add .q s.regs.rsp 24#64 s.flags}

private theorem free_frame {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (start : Cursor initial.rip 52 s) :
    Replay g initial.rip (continuation initial) s [marked initial.rip 52] (finishReserve initial s) := by
  apply retire_at entry start
  · change step ⟨.bin .add .q (.reg .rsp) (.imm 24),4⟩ s = _
    rw [Discv5.Bucket.X86_64.immediate_add s .rsp 24 4 start.live, start.pc,
      site_add initial.rip 52 53 4#64 (by decide)]
    rfl
  · change (⟨s.rip,4,none,none⟩ : Access) = _
    rw [start.pc]
    rfl

private theorem return_at {g : Grants} {initial u : Cpu} (entry : Entry g initial)
    (ready : Cursor initial.rip 59 u) (ptr : u.regs.rsp = initial.regs.rsp)
    (ret : u.mem.readSize .q initial.regs.rsp = continuation initial) :
    Replay g initial.rip (continuation initial) u [.caller ⟨sitePC initial.rip 59,1,some (initial.regs.rsp,8),none⟩]
      (movePC u .rsp (initial.regs.rsp+8#64) (continuation initial)) := by
  apply retire_at entry ready
  · have good : canonical (u.readMem .q (u.regs.get .rsp)) = true := by
      change canonical (u.mem.readSize .q u.regs.rsp) = true
      rw [ptr,ret]
      exact entry.returnCanonical
    change step ⟨.ret,1⟩ u = _
    rw [step_ret_taken ready.live good]
    simp only [Cpu.setReg,Cpu.readMem,Value.writeView_q,Regs.get,ptr,ret,movePC]
    rfl
  · change (⟨u.rip,1,some (u.regs.rsp,8),none⟩ : Access) = _
    rw [ptr,ready.pc]

theorem finish {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (start : Cursor initial.rip 52 s) (sp : s.regs.rsp = initial.regs.rsp-72#64)
    (words : ∀ i < 6, s.mem.readN (saveAddress initial i) 8 = initial.regs.get saves[i]!)
    (ret : s.mem.readSize .q initial.regs.rsp = continuation initial) :
    ∃ t, Replay g initial.rip (continuation initial) s (finishTrace initial) t ∧
      t.rip = continuation initial ∧ t.ms = none ∧ t.regs.rsp = initial.regs.rsp+8#64 ∧
      keptABI initial t ∧ t.mem = s.mem ∧ t.regs.rax = s.regs.rax := by
  let first := finishReserve initial s
  have ready : RestoreCursor initial 0 first := by
    refine ⟨⟨start.loaded,start.live,rfl⟩,?_,words,ret⟩
    change s.regs.rsp+24#64 = initial.regs.rsp-48#64
    rw [sp]
    rw [show 72#64 = 48#64+24#64 from rfl,← BitVec.sub_sub,BitVec.sub_add_cancel]
  obtain ⟨pops,last⟩ := pop_all entry ready 6 (by decide)
  let u := restored initial first 6
  let t := movePC u .rsp (initial.regs.rsp+8#64) (continuation initial)
  have ptr : u.regs.rsp = initial.regs.rsp := by
    have stack := last.sp
    change u.regs.rsp = initial.regs.rsp-0#64 at stack
    rwa [BitVec.sub_zero] at stack
  have retired := return_at entry last.cursor ptr last.returnWord
  have abi : keptABI initial t := by
    simp [keptABI,t,u,restored,first,finishReserve,movePC,restoreReg,saves,Regs.set,Regs.get]
  have mem : t.mem = s.mem := by
    simp only [t,u,first,restored,finishReserve,movePC]
  have rax : t.regs.rax = s.regs.rax := by
    simp [t,u,first,restored,finishReserve,movePC,restoreReg,saves,Regs.set]
  have live : t.ms = none := by
    exact (restored_live initial first 6).trans start.live
  have pc : t.rip = continuation initial := rfl
  have rsp : t.regs.rsp = initial.regs.rsp+8#64 := rfl
  refine ⟨t, ?_,pc,live,rsp,abi,mem,rax⟩
  have path := (free_frame entry start).append (pops.append retired)
  simpa only [finishTrace, List.append_assoc] using path

theorem finish_from_result {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (start : Cursor initial.rip 51 s) (sp : s.regs.rsp = initial.regs.rsp-72#64)
    (words : ∀ i < 6, s.mem.readN (saveAddress initial i) 8 = initial.regs.get saves[i]!)
    (ret : s.mem.readSize .q initial.regs.rsp = continuation initial) :
    ∃ t, Replay g initial.rip (continuation initial) s
        (marked initial.rip 51 :: finishTrace initial) t ∧
      t.rip = continuation initial ∧ t.ms = none ∧ t.regs.rsp = initial.regs.rsp+8#64 ∧
      keptABI initial t ∧ t.mem = s.mem ∧ t.regs.rax = s.regs.r15 := by
  let u := movePC s .rax s.regs.r15 (sitePC initial.rip 52)
  have move := move_at (j:=52) entry start .rax .r15 3 rfl (by decide)
  have next : Cursor initial.rip 52 u := ⟨start.loaded,start.live,rfl⟩
  obtain ⟨t,tail,pc,live,rsp,abi,mem,rax⟩ := finish entry next sp words ret
  refine ⟨t,?_,pc,live,rsp,abi,mem,?_⟩
  · simpa [u,movePC,Regs.get] using move.append tail
  · simpa [u,movePC,Regs.set] using rax

end Discv5.SetEndpoint.X86_64
