import ImportedProofs.Secp256k1PublicKey.X86_64.Arguments
import Proofs.P256ModPow.X86CopyAccess

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (saveWord save_word_effect execute_append)
open Crypto.X25519.Invert.X86_64 (copyPrefix copy_prefix)
open Crypto.P256.ModPow.X86_64 (copy_control)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.X25519.Mul.X86_64 (writes)
open Secp256k1PointAffine.X86_64 (ripLea)

private theorem copy_writes (m : Mem) (stack : Val) (word : Nat → Val) (n : Nat) :
    Crypto.X25519.Mul.Standard.X86_64.writes m stack word n = writes m stack word n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Crypto.X25519.Mul.Standard.X86_64.writes, writes, ih]

def keyStores : List Instr :=
  [saveWord .rsp 0 .r8 4, saveWord .rsp 8 .r9 5, saveWord .rsp 16 .r10 5, saveWord .rsp 24 .r11 5]

def xyPointer : Instr := ripLea .rdx 0x24ed
def zPointer : Instr := ripLea .rdx 0x23cf

def xyCopy : List Instr := copyPrefix .rdx .rsp 0 32 (fun i => if i = 0 then 3 else 4) (fun _ => 5) 8
def zCopy : List Instr := copyPrefix .rdx .rsp 40 96 (fun _ => 4) (fun _ => 5) 4

theorem prepare_code : scalarAndGenerator = ((keyStores ++ [xyPointer]) ++ xyCopy) ++ [zPointer] ++ zCopy := by
  decide +kernel

def keyed (s : Cpu) : Mem :=
  writes s.mem (s.regs.get .rsp) (fun i =>
    (#[s.regs.get .r8, s.regs.get .r9, s.regs.get .r10, s.regs.get .r11])[i]!) 4

set_option linter.unusedSimpArgs false in
theorem store_key (s : Cpu) (live : s.ms = none) :
    execute keyStores s = {s with mem := keyed s, rip := s.rip + 19#64} := by
  simp only [keyStores, execute, List.foldl_cons, List.foldl_nil]
  rw [save_word_effect s .rsp 0 .r8 4 live]
  rw [save_word_effect _ .rsp 8 .r9 5 (by exact live)]
  rw [save_word_effect _ .rsp 16 .r10 5 (by exact live)]
  rw [save_word_effect _ .rsp 24 .r11 5 (by exact live)]
  simp (config := {decide := true}) [keyed, writes, BitVec.add_assoc]

theorem position (s : Cpu) (disp : Val) (live : s.ms = none) :
    step (ripLea .rdx disp) s =
      {s with regs := s.regs.set .rdx (s.rip + 7#64 + disp), rip := s.rip + 7#64} := by
  unfold ripLea
  rw [step_lea .q .rdx _ live rfl]
  simp [Ea.offset, Value.writeView_q]

def xyStart (s : Cpu) : Cpu := step xyPointer (execute keyStores s)
def zStart (s : Cpu) : Cpu := step zPointer (execute xyCopy (xyStart s))

structure CopySeparation (s : Cpu) : Prop where
  xy : ∀ i < 8, ∀ j : Fin 8, 64 ≤
    ((xyStart s).regs.get .rdx + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val -
      ((xyStart s).regs.get .rsp + 32#64)).toNat
  z : ∀ i < 4, ∀ j : Fin 8, 32 ≤
    ((zStart s).regs.get .rdx + BitVec.ofNat 64 (40 + 8 * i) + BitVec.ofNat 64 j.val -
      ((zStart s).regs.get .rsp + 96#64)).toNat

structure Prepared (s t : Cpu) : Prop where
  pc : t.rip = s.rip + 140#64
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbp = s.regs.get .rbp
  xyAddress : (xyStart s).regs.get .rdx = s.rip + 0x2507#64
  zAddress : (zStart s).regs.get .rdx = s.rip + 0x2437#64
  xyMem : (zStart s).mem = writes (keyed s) (s.regs.get .rsp + 32#64) (fun i =>
    (keyed s).readSize .q (s.rip + 0x2507#64 + BitVec.ofNat 64 (8 * i))) 8
  memory : t.mem = writes (zStart s).mem (s.regs.get .rsp + 96#64) (fun i =>
    (zStart s).mem.readSize .q (s.rip + 0x2437#64 + BitVec.ofNat 64 (40 + 8 * i))) 4

set_option maxRecDepth 22000 in
set_option maxHeartbeats 12000000 in
theorem prepare_effect (s : Cpu) (live : s.ms = none) (apart : CopySeparation s) :
    Prepared s (execute scalarAndGenerator s) := by
  have start : xyStart s =
      {s with mem := keyed s, regs := s.regs.set .rdx (s.rip + 0x2507#64), rip := s.rip + 26#64} := by
    unfold xyStart
    rw [store_key s live, xyPointer, position _ _ (by exact live)]
    simp [BitVec.add_assoc]
  let x := xyStart s
  have xl : x.ms = none := by rw [show x = _ from start]; exact live
  have xy := copy_prefix x .rdx .rsp 0 32 (fun i => if i = 0 then 3 else 4) (fun _ => 5) 8 xl
    (by decide) (by decide) (by
      intro i hi j
      simpa only [Nat.zero_add] using apart.xy i hi j)
  have ctl := copy_control x .rdx .rsp 0 32 (fun i => if i = 0 then 3 else 4) (fun _ => 5) 8 xl (by decide)
  let before := execute xyCopy x
  have ptr := position before 0x23cf ctl.live
  let z := zStart s
  have zEq : z = {before with
      regs := before.regs.set .rdx (before.rip + 7#64 + 0x23cf#64)
      rip := before.rip + 7#64} := ptr
  have zl : z.ms = none := (congrArg Cpu.ms zEq).trans ctl.live
  have zCopyDone := copy_prefix z .rdx .rsp 40 96 (fun _ => 4) (fun _ => 5) 4 zl
    (by decide) (by decide) apart.z
  have zCtl := copy_control z .rdx .rsp 40 96 (fun _ => 4) (fun _ => 5) 4 zl (by decide)
  have keep (r : GPR) (noA : r ≠ .rax) (noD : r ≠ .rdx) : z.regs.get r = s.regs.get r := by
    change (zStart s).regs.get r = _
    rw [show zStart s = _ from zEq]
    simp only [Regs.get_set_ne _ _ _ _ noD.symm]
    rw [show before.regs.get r = _ from ctl.regs r noA, show x = _ from start,
      Regs.get_set_ne _ _ _ _ noD.symm]
  have zPC : z.rip = s.rip + 104#64 := by
    rw [show z.rip = _ from congrArg Cpu.rip zEq, show before.rip = _ from ctl.pc, show x = _ from start]
    change s.rip + 26#64 + 71#64 + 7#64 = _
    simp only [BitVec.add_assoc]
    rfl
  have zAddr : z.regs.get .rdx = s.rip + 0x2437#64 := by
    rw [show z = _ from zEq, Regs.get_set_same, show before.rip = _ from ctl.pc, show x = _ from start]
    change s.rip + 26#64 + 71#64 + 7#64 + 0x23cf#64 = _
    simp only [BitVec.add_assoc]
    rfl
  have model : execute scalarAndGenerator s = execute zCopy z := by
    simp only [prepare_code, execute_append, z, zStart]
    rfl
  rw [model]
  refine ⟨?_, zCtl.live, (zCtl.regs .rsp (by decide)).trans (keep _ (by decide) (by decide)),
    (zCtl.regs .rbp (by decide)).trans (keep _ (by decide) (by decide)), ?_, zAddr, ?_, ?_⟩
  · rw [show (execute zCopy z).rip = _ from zCtl.pc, zPC]
    change s.rip + 104#64 + 36#64 = _
    simp only [BitVec.add_assoc]
    rfl
  · rw [start, Regs.get_set_same]
  · rw [show z.mem = before.mem from (congrArg Cpu.mem zEq).trans rfl, show before.mem = _ from xy.memory, show x = _ from start]
    simp [Regs.get_set_same, Regs.get_set_ne, copy_writes]
  · unfold zCopy
    rw [zCopyDone.memory, keep .rsp (by decide) (by decide), zAddr, copy_writes]

open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.P256.ModPow.X86_64 (copy_public)

set_option linter.unusedSimpArgs false in
private theorem key_stores_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) : publicEvents keyStores s = publicEvents keyStores t := by
  simp only [keyStores, publicEvents]
  rw [save_word_effect s .rsp 0 .r8 4 ls, save_word_effect t .rsp 0 .r8 4 lt]
  rw [save_word_effect _ .rsp 8 .r9 5 (by exact ls), save_word_effect _ .rsp 8 .r9 5 (by exact lt)]
  rw [save_word_effect _ .rsp 16 .r10 5 (by exact ls), save_word_effect _ .rsp 16 .r10 5 (by exact lt)]
  simp [saveWord, Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Crypto.ChaCha20.X86_64.fromReg,
    Ea.addr, Ea.offset, pc, sp]

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
theorem prepare_public {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    publicEvents scalarAndGenerator s = publicEvents scalarAndGenerator t := by
  have first (u : Cpu) (live : u.ms = none) : xyStart u =
      {u with mem := keyed u, regs := u.regs.set .rdx (u.rip + 0x2507#64), rip := u.rip + 26#64} := by
    unfold xyStart
    rw [store_key u live, xyPointer, position _ _ (by exact live)]
    simp [BitVec.add_assoc]
  have xS : (xyStart s).ms = none := by rw [first s ls]; exact ls
  have xT : (xyStart t).ms = none := by rw [first t lt]; exact lt
  have xPc : (xyStart s).rip = (xyStart t).rip := by rw [first s ls, first t lt, pc]
  have xInput : (xyStart s).regs.get .rdx = (xyStart t).regs.get .rdx := by
    rw [first s ls, first t lt, Regs.get_set_same, Regs.get_set_same, pc]
  have xStack : (xyStart s).regs.get .rsp = (xyStart t).regs.get .rsp := by
    rw [first s ls, first t lt, Regs.get_set_ne _ _ _ _ (by decide),
      Regs.get_set_ne _ _ _ _ (by decide), sp]
  have xy := copy_public .rdx .rsp 0 32 (fun i => if i = 0 then 3 else 4) (fun _ => 5) 8
    xS xT (by decide) (by decide) xPc xInput xStack
  have fS := copy_control (xyStart s) .rdx .rsp 0 32 (fun i => if i = 0 then 3 else 4) (fun _ => 5) 8 xS (by decide)
  have fT := copy_control (xyStart t) .rdx .rsp 0 32 (fun i => if i = 0 then 3 else 4) (fun _ => 5) 8 xT (by decide)
  let u := execute xyCopy (xyStart s)
  let v := execute xyCopy (xyStart t)
  have beforePC : u.rip = v.rip := fS.pc.trans ((congrArg (· + 71#64) xPc).trans fT.pc.symm)
  have beforeStack : u.regs.get .rsp = v.regs.get .rsp :=
    (fS.regs _ (by decide)).trans (xStack.trans (fT.regs _ (by decide)).symm)
  have zModel (w : Cpu) (r : Cpu) (identify : r = execute xyCopy (xyStart w)) (live : r.ms = none) :
      zStart w = {r with regs := r.regs.set .rdx (r.rip + 7#64 + 0x23cf#64), rip := r.rip + 7#64} := by
    subst r
    exact position _ _ live
  have zs := zModel s u rfl fS.live
  have zt := zModel t v rfl fT.live
  have zPc : (zStart s).rip = (zStart t).rip := by rw [zs, zt, beforePC]
  have zInput : (zStart s).regs.get .rdx = (zStart t).regs.get .rdx := by
    rw [zs, zt, Regs.get_set_same, Regs.get_set_same, beforePC]
  have zStack : (zStart s).regs.get .rsp = (zStart t).regs.get .rsp := by
    rw [zs, zt, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide), beforeStack]
  have zS : (zStart s).ms = none := by rw [zs]; exact fS.live
  have zT : (zStart t).ms = none := by rw [zt]; exact fT.live
  have z := copy_public .rdx .rsp 40 96 (fun _ => 4) (fun _ => 5) 4
    zS zT (by decide) (by decide) zPc zInput zStack
  have firstLEA : publicEvents [xyPointer] (execute keyStores s) =
      publicEvents [xyPointer] (execute keyStores t) := by
    rw [store_key s ls, store_key t lt]
    change [(s.rip + 19#64, _, [])] = [(t.rip + 19#64, _, [])]
    rw [pc]
  have secondLEA : publicEvents [zPointer] u = publicEvents [zPointer] v := by
    change [(u.rip, _, [])] = [(v.rip, _, [])]
    rw [beforePC]
  rw [prepare_code]
  simp only [publicEvents_append, execute_append]
  change ((((publicEvents keyStores s ++ publicEvents [xyPointer] (execute keyStores s)) ++
    publicEvents xyCopy (xyStart s)) ++ publicEvents [zPointer] u) ++ publicEvents zCopy (zStart s)) =
    ((((publicEvents keyStores t ++ publicEvents [xyPointer] (execute keyStores t)) ++
      publicEvents xyCopy (xyStart t)) ++ publicEvents [zPointer] v) ++ publicEvents zCopy (zStart t))
  rw [key_stores_public pc sp ls lt, firstLEA, show publicEvents xyCopy (xyStart s) =
    publicEvents xyCopy (xyStart t) from xy, secondLEA, show publicEvents zCopy (zStart s) = publicEvents zCopy (zStart t) from z]

end Discv5.Imported.Secp256k1PublicKey.X86_64
