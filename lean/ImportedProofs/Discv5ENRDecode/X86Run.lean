import ImportedProofs.Discv5ENRDecode.X86Block

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

structure Run (a : Authority) (s : Cpu) (ops : List Instr) (t : Cpu) : Prop where
  grants : DataGrants a ops s
  effect : execute ops s = t
  live : t.ms = none

variable {a : Authority} {s t u : Cpu} {xs ys : List Instr}

theorem Run.append (left : Run a s xs t) (right : Run a t ys u) : Run a s (xs ++ ys) u := by
  refine ⟨?_, ?_, right.live⟩
  · rw [Crypto.Poly1305.X86_64.data_grants_append, left.effect]
    exact ⟨left.grants, right.grants⟩
  · rw [Crypto.Poly1305.X86_64.execute_append, left.effect, right.effect]

theorem Run.replay {b : Block} {layout : LinkLayout} {base : Val}
    (r : Run a s b.ops t) (pc : s.rip = base + BitVec.ofNat 64 b.pc)
    (image : loaded (chunks layout) base s) (code : CodeAuthority (chunks layout) base a) :
    LinkedReplay (family base layout) a s (parentTrace b.ops s) t := by
  rw [← r.effect]
  exact b.replay pc image code r.grants (r.effect.symm ▸ r.live)

def baseAddress (src : GPR) (disp : Val) : Ea := {base := some src, disp := disp}

theorem address_at (s : Cpu) (src : GPR) (disp pc : Val) :
    (baseAddress src disp).addr s pc = s.regs.get src + disp := by
  simp [baseAddress, Ea.addr, Ea.offset]

def moveAddress (s : Cpu) (dst src : GPR) (disp : Val) (n : Nat) : Cpu :=
  {s with
    regs := s.regs.set dst (s.regs.get src + disp), rip := s.rip + BitVec.ofNat 64 n}

def loadWord (s : Cpu) (dst src : GPR) (disp : Val) (n : Nat) : Cpu :=
  {s with
    regs := s.regs.set dst (s.mem.readSize .q (s.regs.get src + disp)),
    rip := s.rip + BitVec.ofNat 64 n}

def storeWord (s : Cpu) (dst : GPR) (disp : Val) (src : GPR) (n : Nat) : Cpu :=
  {s with
    mem := s.mem.writeSize .q (s.regs.get dst + disp) (s.regs.get src),
    rip := s.rip + BitVec.ofNat 64 n}

def addReg (s : Cpu) (dst src : GPR) (n : Nat) : Cpu :=
  {s with
    regs := s.regs.set dst (s.regs.get dst + s.regs.get src),
    flags := Flags.add .q (s.regs.get dst) (s.regs.get src) s.flags
    rip := s.rip + BitVec.ofNat 64 n}

theorem run_lea (a : Authority) (s : Cpu) (dst src : GPR) (disp : Val) (n : Nat) (live : s.ms = none) :
    Run a s [⟨.lea .q dst (baseAddress src disp), n⟩] (moveAddress s dst src disp n) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [step_lea _ _ _ live rfl]
  simp [moveAddress, baseAddress, Ea.offset, Value.writeView_q]

theorem run_load (a : Authority) (s : Cpu) (dst src : GPR) (disp : Val) (n : Nat) (live : s.ms = none)
    (read : DataPermitted a ⟨false, s.regs.get src + disp, 8⟩) :
    Run a s [⟨.mov .q (.reg dst) (.mem (baseAddress src disp)), n⟩] (loadWord s dst src disp n) := by
  refine ⟨⟨⟨[⟨false, s.regs.get src + disp, 8⟩], ?_, by simpa using read⟩, trivial⟩, ?_, live⟩
  · change some [(⟨false, (baseAddress src disp).addr s (s.rip + BitVec.ofNat 64 n), 8⟩ :
      Crypto.ARM64.Imported.DataAccess)] = _
    rw [address_at]
  · simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [step_mov_reg_mem _ _ _ live rfl, address_at, Value.writeView_q]
    rfl

theorem run_store (a : Authority) (s : Cpu) (dst : GPR) (disp : Val) (src : GPR) (n : Nat)
    (live : s.ms = none) (write : DataPermitted a ⟨true, s.regs.get dst + disp, 8⟩) :
    Run a s [⟨.mov .q (.mem (baseAddress dst disp)) (.reg src), n⟩] (storeWord s dst disp src n) := by
  refine ⟨⟨⟨[⟨true, s.regs.get dst + disp, 8⟩], ?_, by simpa using write⟩, trivial⟩, ?_, live⟩
  · change some [(⟨true, (baseAddress dst disp).addr s (s.rip + BitVec.ofNat 64 n), 8⟩ :
      Crypto.ARM64.Imported.DataAccess)] = _
    rw [address_at]
  · simp only [execute, List.foldl_cons, List.foldl_nil]
    rw [step_mov_mem_reg _ _ _ live rfl, address_at]
    simp [storeWord, Cpu.getReg, Value.trunc_q]

theorem run_add (a : Authority) (s : Cpu) (dst src : GPR) (n : Nat) (live : s.ms = none) :
    Run a s [⟨.bin .add .q (.reg dst) (.reg src), n⟩] (addReg s dst src n) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [step_add_reg_reg _ _ _ live]
  simp [addReg, Cpu.getReg, Value.trunc_q, Flags.addResult, Value.writeView_q]

end Discv5.ENRDecode.X86_64
