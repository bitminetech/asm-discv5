import ImportedProofs.Secp256k1Sign.WhoKdfFrameRISCV64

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


open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.RecordChange.RISCV64 (projection)

variable {j : Nat} {side : Party} {u : CPU} {pt qt : Vector UInt8 33}
    {a b : PartySpace} {ev : List Copy.RISCV64.Access}
    {other : TranslatedMemory} {memory} {d : Runtime other memory}
    {m' n' z' : RegisterMachine}

open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.Reseed.RISCV64 (NativeEffects)
open Discv5.RecordChange.RISCV64 (Projected)
open Discv5.DeriveKeys.RISCV64 (World Invocation Live)
open Crypto.ARM64.Imported (caller_region_contains_offset)

attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference
variable {child : TranslatedMemory} {v : CPU} {l : LinkLayout}

def shared (s : CPU) (i : Input) (q : Addr) :=
  held i q ∨ i.layout.actions.Contains q ∨ savedAt s q

/-- The nested execution can restrict its virtual permissions at the return address.
The two views of shared data must name the same physical memory. -/
structure Window (r : Runtime layout ordinary) (i : Input) (child : TranslatedMemory)
    (ram : Addr → Prop) : Prop where
  visible : ∀ q, shared r.initial i q →
    layout.observed q ∧ child.observed q ∧ layout.backing q = child.backing q
  included : ∀ q, ram q → ordinary q
  code : ∀ q, (r.initial.mem.perm q).x = true → layout.observed q → ¬ram (layout.backing q)

structure Across (s : CPU) (i : Input) (t u : CPU) : Prop where
  pc : t.pc = u.pc
  reg : ∀ r, t.reg r = u.reg r
  mem : ∀ q, shared s i q → t.mem.read8 q = u.mem.read8 q

variable {ram : Addr → Prop}

theorem Window.cross (w : Window r i child ram)
    (x : VirtualState layout m t) (y : VirtualState child m u) : Across r.initial i t u := by
  refine ⟨Option.some.inj (x.regs.pc.symm.trans y.regs.pc),
    fun q => Option.some.inj ((x.regs.gprs q).symm.trans (y.regs.gprs q)),?_⟩
  intro q hit
  obtain ⟨a,b,c⟩ := w.visible q hit
  rw [← x.ram q a,← y.ram q b,c]

theorem Across.flip (h : Across s i t u) : Across s i u t :=
  ⟨h.pc.symm,fun q => (h.reg q).symm,fun q hit => (h.mem q hit).symm⟩

theorem Across.intact (h : Across s i t u) (kept : Intact s i u) : Intact s i t :=
  ⟨kept.valid,kept.queue.trans ⟨kept.valid.actions.1,fun q hit => h.mem q (.inr (.inl hit))⟩,
    fun q hit => (h.mem q (.inr (.inr hit))).trans (kept.saved q hit)⟩

theorem Across.active (h : Across s i t u) (a : Active s i j u) : Active s i j t :=
  ⟨(h.reg _).trans a.stack,(h.reg _).trans a.slot,(h.reg _).trans a.state,
    (h.reg _).trans a.challenge,(h.reg _).trans a.work⟩

theorem Across.derive (h : Across s i t u) (a : DeriveCall l s i j u) : DeriveCall l s i j t := by
  refine ⟨h.active a.toActive,h.pc.trans a.pc,(h.reg _).trans a.back,?_⟩
  rw [← a.ptr]
  simp only [DeriveKeys.RISCV64.buffers,h.reg]

theorem physical_fixed (x : RegistersAgree m t) (y : RegistersAgree n u)
    (gp : u.reg 3 = t.reg 3) (tp : u.reg 4 = t.reg 4) :
    n.regs.get? .x3 = m.regs.get? .x3 ∧ n.regs.get? .x4 = m.regs.get? .x4 := by
  have a := (y.gprs 3).trans ((congrArg some gp).trans (x.gprs 3).symm)
  have b := (y.gprs 4).trans ((congrArg some tp).trans (x.gprs 4).symm)
  change (n.regs.get? .x3).map id = (m.regs.get? .x3).map id at a
  change (n.regs.get? .x4).map id = (m.regs.get? .x4).map id at b
  simp only [Option.map_id] at a b
  exact ⟨a,b⟩

theorem Running.resume_window (h : Running r m s) (w : Window r i child ram)
    (x : VirtualState child m t) (y : VirtualState child n u)
    (sys : SystemRegistersAgree m n) (frame : RAMFrame ram m n) (effects : NativeEffects m n)
    (gp : u.reg 3 = t.reg 3) (tp : u.reg 4 = t.reg 4) :
    Running r n (projection layout n s) ∧ Across r.initial i (projection layout n s) u := by
  obtain ⟨g,f⟩ := physical_fixed x.regs y.regs gp tp
  have p : Projected layout ordinary m n s := from_registers h.mapped y.regs g f sys
    (fun q off => frame q (fun hit => off (w.included q hit))) effects
  refine ⟨h.resume p ?_,w.cross p.mapped y⟩
  intro q exec
  rw [← h.permission] at exec
  exact project_unchanged h.mapped frame q (w.code q exec)

end Discv5.OnWhoareyou.RISCV64
