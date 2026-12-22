import ImportedProofs.Discv5ReseedRISCV64.Eager
import ImportedProofs.Secp256k1Sign.WhoReplayRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeProjectionRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Discv5.RecordChange.RISCV64 (Projected projection)
open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerWrite PeerLocalPath
  NativeEffects SamePermission KeepsEager projection_eager step_eager)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

set_option maxHeartbeats 4200000
set_option maxRecDepth 38000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {base : Addr}
    {m n : RegisterMachine} {s t : CPU}

def applyArgs (ops : List Instruction) (s : CPU) := ops.foldl (fun q i => i.step q) s

theorem LogicalLocalPath.resident {l} {sites} (path : LogicalLocalPath l base s sites t)
    (code : Installed l base s) : Installed l base t ∧ SamePermission s t := by
  induction path with
  | nil => exact ⟨code,fun _ => rfl⟩
  | @cons s out site tail op step _ ih =>
    obtain ⟨loaded,same⟩ := ih (code.after step)
    exact ⟨loaded,fun p => (op.permissions s p).symm.trans (same p)⟩

structure Runtime (layout : TranslatedMemory) (ordinary : Addr → Prop) where
  link : LinkLayout
  initial : CPU
  entered : RegisterMachine
  platform : PeerPlatform layout ordinary entered initial
  aligned : ∀ c : Edge, Sail.BitVec.access (initial.pc + relative link c) 0 = 0#1
  reads : Addr → Prop
  schedule : Nat → Option (PeerWrite layout ordinary)

variable {r : Runtime layout ordinary}

structure Running (r : Runtime layout ordinary) (m : RegisterMachine) (s : CPU) : Prop where
  loaded : Installed r.link r.initial.pc s
  mapped : VirtualState layout m s
  system : SystemRegistersAgree r.entered m
  permission : SamePermission r.initial s
  eager : ∀ q, r.reads q → r.initial.mem.isLazyFree q = false → s.mem.isLazyFree q = false
  ram : RAMFrame ordinary r.entered m
  effects : NativeEffects r.entered m
  gp : s.reg 3 = r.initial.reg 3
  tp : s.reg 4 = r.initial.reg 4

def Runtime.peers (r : Runtime layout ordinary) (tick size : Nat) :=
  List.ofFn (fun i : Fin size => r.schedule (tick + i.val))

def Runtime.localRun (r : Runtime layout ordinary) (tick : Nat)
    (m : RegisterMachine) (s : CPU) (b : Segment) (n : RegisterMachine) :=
  ScheduledLocal layout ordinary r.link r.initial.pc m (r.peers tick (OnWhoareyou.RISCV64.block r.link b.part).length)
    (OnWhoareyou.RISCV64.block r.link b.part) (wrapperObservations s (OnWhoareyou.RISCV64.block r.link b.part)) n

def Runtime.callRun (r : Runtime layout ordinary) (tick : Nat)
    (m : RegisterMachine) (c : Edge) (n : RegisterMachine) :=
  PeerLocalPath layout ordinary m [r.schedule tick] [(callSite r.link c).instr] n ∧
    ∀ a ∈ fetches r.link c r.initial.pc, a.Within layout.observed

theorem args_eager (ops : List Instruction) (s : CPU) :
    KeepsEager s.mem (applyArgs ops s).mem := by
  induction ops generalizing s with
  | nil => exact fun _ h => h
  | cons op rest ih => exact (step_eager op s).trans (ih (op.step s))

theorem Segment.fixed (b : Segment) (s : CPU) :
    (applyArgs b.ops s).reg 3 = s.reg 3 ∧ (applyArgs b.ops s).reg 4 = s.reg 4 := by
  cases b <;> simp (config := {decide := true}) [Segment.ops,applyArgs,
    prepare,foundTest,pendingTest,drawArgs,publicArgs,
    keyTest,copyLocalArgs,copyRemoteArgs,deriveArgs,derivedTest,
    signArgs,signedTest,copyPointArgs,installArgs,copyIdArgs,
    storeCounterArgs,attachArgs,copyRecordArgs,messageArgs,encodeArgs,
    encodedTest,sendArgs,copyNonceArgs,resendArgs,RecordChange.RISCV64.exitOps,
    sequenceTest,saves,savedRegs,arguments,RecordChange.RISCV64.savedRegs,
    Instruction.step,CPU.advance,CPU.reg,CPU.put,CPU.write]
  all_goals split <;> simp (config := {decide := true})

theorem Running.block (h : Running r m s) (tick : Nat) (b : Segment)
    (ip : s.pc = r.initial.pc + BitVec.ofNat 64 (offset b.part))
    (access : ∀ a ∈ b.operands s, a.permitted s.mem = true) :
    ∃ n, r.localRun tick m s b n ∧ Running r n (applyArgs b.ops s) := by
  obtain ⟨code,same⟩ := (b.execution h.loaded ip access).resident h.loaded
  obtain ⟨n,run,v,sys,ram⟩ := (b.execution h.loaded ip access).scheduled r.platform h.mapped
    h.system h.permission h.ram (r.peers tick (OnWhoareyou.RISCV64.block r.link b.part).length) (by simp [Runtime.peers])
  have effects := run.nativeEffects
  exact ⟨n,run,code,v,h.system.trans sys,fun p => (h.permission p).trans (same p),
    fun q hq old => args_eager b.ops s q (h.eager q hq old),
    h.ram.trans ram,h.effects.trans effects,
    (b.fixed s).1.trans h.gp,(b.fixed s).2.trans h.tp⟩

theorem Running.call (h : Running r m s) (tick : Nat) (c : Edge)
    (ip : s.pc = r.initial.pc + BitVec.ofNat 64 (callOffset c)) :
    ∃ n, r.callRun tick m c n ∧ Running r n (entryState r.link c r.initial.pc s) := by
  obtain ⟨even,fetch,bits⟩ := h.loaded.instructions _ (member r.link c)
  have pc : s.pc = r.initial.pc + BitVec.ofNat 64 (callSite r.link c).offset := by rw [location,ip]
  have same : ({s with pc := r.initial.pc + BitVec.ofNat 64 (callSite r.link c).offset} : CPU) = s :=
    by rw [← pc]
  obtain ⟨n,run,v,sys,ram,eff,reads⟩ := scheduled r.link c r.initial.pc r.platform pc
    (by rw [pc];exact bits) h.mapped h.system h.permission h.ram (same ▸ fetch) (pc ▸ even)
    (r.aligned c) (r.schedule tick)
  have effects := (Reseed.RISCV64.applyPeer_effects m (r.schedule tick)).trans eff
  have loaded : Installed r.link r.initial.pc (entryState r.link c r.initial.pc s) :=
    h.loaded.retained (fun _ => rfl) (fun _ _ => rfl)
  have fixed : (entryState r.link c r.initial.pc s).reg 3 = s.reg 3 ∧
      (entryState r.link c r.initial.pc s).reg 4 = s.reg 4 := by
    simp (config := {decide := true}) [entryState,CPU.reg,CPU.put]
  exact ⟨n,⟨run,reads⟩,loaded,v,h.system.trans sys,h.permission,h.eager,h.ram.trans ram,h.effects.trans effects,
    fixed.1.trans h.gp,fixed.2.trans h.tp⟩

theorem Running.resume (h : Running r m s) (p : Projected layout ordinary m n s)
    (code : ∀ q, (s.mem.perm q).x = true → (projection layout n s).mem.read8 q = s.mem.read8 q) :
    Running r n (projection layout n s) :=
  ⟨h.loaded.retained p.same (fun _ hj => code _ (h.loaded.executable _ hj)),p.mapped,h.system.trans p.system,
    fun q => (h.permission q).trans (p.same q),fun q hq old => projection_eager _ _ _ q (h.eager q hq old),
    h.ram.trans p.ram,h.effects.trans p.effects,p.gp.trans h.gp,p.tp.trans h.tp⟩

end Discv5.OnWhoareyou.RISCV64
