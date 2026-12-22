import ImportedProofs.Secp256k1Sign.WhoRandomEntryRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}


open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.RecordChange.RISCV64 (Projected)
open Discv5.Reseed.RISCV64 (NativeEffects projectedCPU projectedMemory projected_permissions_rwx
    projected_read projected_reg)
open Discv5.Random.RISCV64 (ExactRun Boundary ticks run_wrapper_fixed)
open Discv5.SendMessage.RISCV64 (Scheduled scheduled_steps)
open Discv5.PacketEncode.RISCV64 (translation)

theorem mapped_projection (reg : RegistersAgree n t) :
    VirtualState layout n (projection layout n s) := by
  refine ⟨⟨?_,?_⟩,fun _ seen => (projected_read seen).symm⟩
  · change n.regs.get? .PC = some ((n.regs.get? .PC).getD 0)
    rw [reg.pc]
    rfl
  · intro q
    unfold projection
    rw [projected_reg,reg.gprs]
    rfl

theorem from_registers (before : VirtualState layout m s) (reg : RegistersAgree n t)
    (gp : n.regs.get? .x3 = m.regs.get? .x3) (tp : n.regs.get? .x4 = m.regs.get? .x4)
    (sys : SystemRegistersAgree m n) (ram : RAMFrame ordinary m n)
    (effects : NativeEffects m n) : Projected layout ordinary m n s := by
  refine ⟨mapped_projection reg,fun q => (projected_permissions_rwx _ _ _ q).symm,
    ?_,?_,sys,ram,effects⟩
  · unfold projection
    rw [projected_reg,show readGpr n 3 = readGpr m 3 from congrArg (Option.map id) gp,
      before.regs.gprs]
    rfl
  · unfold projection
    rw [projected_reg,show readGpr n 4 = readGpr m 4 from congrArg (Option.map id) tp,
      before.regs.gprs]
    rfl

theorem project_unchanged (v : VirtualState layout m s) {allowed : Addr → Prop}
    (ram : RAMFrame allowed m n) (q : Addr) (free : layout.observed q → ¬allowed (layout.backing q)) :
    (projection layout n s).mem.read8 q = s.mem.read8 q := by
  by_cases h : layout.observed q
  · have mapped : (projection layout n s).mem.read8 q =
        (n.mem[(layout.backing q).toNat]?).getD 0 := projected_read h
    rw [mapped,ram _ (free h),v.ram q h]
  · simp only [projection,projectedCPU,projectedMemory,Arm64.Memory.read8,h,↓reduceIte]

variable {a : DrawSpace} {link : Hash.RISCV64.LinkedImage} {tr : List Access}

structure RandomSpace (r : Runtime layout ordinary) (a : DrawSpace) : Prop where
  permitted : ∀ q, a.owned q → ordinary q
  free : ∀ q, (r.initial.mem.perm q).x = true → layout.observed q → ¬a.owned (layout.backing q)

theorem Running.resume_random (h : Running r m s) (space : RandomSpace r a)
    (entry : Boundary (translation p a.seen a.owned) a.ordinary a.copy link s m)
    (run : ExactRun (translation p a.seen a.owned) a.ordinary a.copy link s m
      (List.replicate (ticks link s) none) tr n)
    (path : Scheduled (translation p a.seen a.owned) a.ordinary m
      (List.replicate (ticks link s) none) n)
    (gp : n.regs.get? .x3 = m.regs.get? .x3) (tp : n.regs.get? .x4 = m.regs.get? .x4) :
    Running r n (projection layout n s) := by
  obtain ⟨v,_,_,_,_,view,sys,_,effects,stages,_⟩ :=
    run_wrapper_fixed entry.entry (List.replicate (ticks link s) none) (List.length_replicate ..)
  have same := path.unique (scheduled_steps stages)
  subst v
  have ram : RAMFrame a.owned m n := run.native.physical (fun _ hit => hit) (by
    intro peer mem
    simp at mem)
  refine h.resume (from_registers h.mapped view.regs gp tp sys
    (fun q out => ram q (fun hit => out (space.permitted q hit))) effects) ?_
  intro q exec
  rw [← h.permission] at exec
  exact project_unchanged h.mapped ram q (space.free q exec)

end Discv5.OnWhoareyou.RISCV64
