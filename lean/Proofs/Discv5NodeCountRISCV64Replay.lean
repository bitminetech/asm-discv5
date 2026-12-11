import Proofs.Discv5NodeCountRISCV64Fetch
import Proofs.Discv5NodeCountRISCV64Execute
import Reference.Discv5NodeCount

namespace Discv5.Model.NodeCount.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LoadBE.RISCV64 (Encoding Site Machine)

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

theorem site_member (index : Fin 28) : siteAt index ∈ sites :=
  List.getElem_mem index.isLt

def sequentialTarget (base : Address) (index : Fin 28) : Address :=
  sitePC base index + BitVec.ofNat 64 (siteAt index).encoding.width

def prepared (base : Address) (index : Fin 28) (s : Machine) : Machine :=
  put s .nextPC (sequentialTarget base index)

theorem prepared_preserves (base : Address) (index : Fin 28) (s : Machine) :
    Preserves s (prepared base index s) :=
  update_preserves s .nextPC _ rfl

theorem fetched_step {mapping : LinuxMapping} {initial before written : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (index : Fin 28) (beforeProtected : Preserves initial before)
    (atPC : before.regs.get? .PC = some (sitePC base index))
    (handler : (executeScalar (siteAt index).scalar).run (prepared base index before) =
      .ok (.Retire_Success ()) written)
    (target : Address) (next : written.regs.get? .nextPC = some target) :
    Replay base before [observe base (siteAt index) before] (put written .PC target) := by
  obtain ⟨compressed, landingPads⟩ := env.platform.profile before beforeProtected
  refine .next (siteAt index) (site_member index) atPC
    (fetch_site (env.platform.fetchRAM before beforeProtected) env.image env.valid env.aligned compressed (site_member index) atPC)
    (decoded_with_extensions before compressed landingPads (site_member index)) ?_ (.done _)
  exact retire_site (site_member index) _ _ atPC handler next

def advanced (base : Address) (index : Fin 28) (s : Machine) : Machine :=
  put (prepared base index s) .PC (sequentialTarget base index)

def writeAdvanced (base : Address) (index : Fin 28) (s : Machine)
    (register : Register) (value : RegisterType register) : Machine :=
  put (put (prepared base index s) register value) .PC (sequentialTarget base index)

def branchTo (base : Address) (index : Fin 28) (s : Machine) (target : Address) : Machine :=
  put (put (prepared base index s) .nextPC target) .PC target

theorem Replay.trans {base : Address} {a b c : Machine} {x y : List Observation}
    (first : Replay base a x b) (next : Replay base b y c) :
    Replay base a (x ++ y) c := by
  induction first with
  | done => exact next
  | next site member atPC fetched decoded retired _ ih =>
    exact .next site member atPC fetched decoded retired (ih next)

/-- The proof records the frame of each actual fetched step separately. The
underlying machine relation itself contains no framing premise. -/
inductive FramedReplay (base : Address) : Machine → List Observation → Machine → Prop where
  | done (s : Machine) : FramedReplay base s [] s
  | next {s after final : Machine} {event : Observation} {tail : List Observation}
      (retired : Replay base s [event] after) (frame : Preserves s after)
      (rest : FramedReplay base after tail final) : FramedReplay base s (event :: tail) final

theorem FramedReplay.trans {base : Address} {a b c : Machine} {x y : List Observation}
    (first : FramedReplay base a x b) (next : FramedReplay base b y c) :
    FramedReplay base a (x ++ y) c := by
  induction first with
  | done => exact next
  | next retired frame _ ih => exact .next retired frame (ih next)

theorem FramedReplay.raw {base : Address} {s final : Machine} {trace : List Observation}
    (run : FramedReplay base s trace final) : Replay base s trace final := by
  induction run with
  | done => exact .done _
  | next retired _ _ ih => exact retired.trans ih

theorem FramedReplay.kept {base : Address} {s final : Machine} {trace : List Observation}
    (run : FramedReplay base s trace final) : Preserves s final := by
  induction run with
  | done => exact Preserves.refl _
  | next _ frame _ ih => exact frame.trans ih

theorem write_advance_step {mapping : LinuxMapping} {initial before : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (index : Fin 28) (beforeProtected : Preserves initial before)
    (atPC : before.regs.get? .PC = some (sitePC base index))
    (register : Register) (value : RegisterType register) (allowed : writable register = true)
    (notPC : .nextPC ≠ register)
    (handler : (executeScalar (siteAt index).scalar).run (prepared base index before) =
      .ok (.Retire_Success ()) (put (prepared base index before) register value)) :
    let after := writeAdvanced base index before register value
    FramedReplay base before [observe base (siteAt index) before] after ∧ Preserves before after := by
  have next : (put (prepared base index before) register value).regs.get? .nextPC =
      some (sequentialTarget base index) := by
    rw [read_put_other _ _ _ _ notPC]
    exact read_put before .nextPC _
  have frame := (prepared_preserves base index before).trans
    ((update_preserves _ register value allowed).trans (update_preserves _ .PC (sequentialTarget base index) rfl))
  exact ⟨.next (fetched_step env index beforeProtected atPC handler _ next) frame (.done _), frame⟩

theorem advance_step {mapping : LinuxMapping} {initial before : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (index : Fin 28) (beforeProtected : Preserves initial before)
    (atPC : before.regs.get? .PC = some (sitePC base index))
    (handler : (executeScalar (siteAt index).scalar).run (prepared base index before) =
      .ok (.Retire_Success ()) (prepared base index before)) :
    let after := advanced base index before
    FramedReplay base before [observe base (siteAt index) before] after ∧ Preserves before after := by
  have frame := (prepared_preserves base index before).trans (update_preserves _ .PC (sequentialTarget base index) rfl)
  exact ⟨.next (fetched_step env index beforeProtected atPC handler _ (read_put before .nextPC _))
    frame (.done _), frame⟩

theorem branch_step {mapping : LinuxMapping} {initial before : Machine} {base : Address}
    {leaseA leaseB : Region} (env : ReplayEnvironment mapping initial base leaseA leaseB)
    (index : Fin 28) (beforeProtected : Preserves initial before)
    (atPC : before.regs.get? .PC = some (sitePC base index))
    (target : Address)
    (handler : (executeScalar (siteAt index).scalar).run (prepared base index before) =
      .ok (.Retire_Success ()) (put (prepared base index before) .nextPC target)) :
    let after := branchTo base index before target
    FramedReplay base before [observe base (siteAt index) before] after ∧ Preserves before after := by
  have frame := (prepared_preserves base index before).trans
    ((update_preserves _ .nextPC target rfl).trans (update_preserves _ .PC target rfl))
  exact ⟨.next (fetched_step env index beforeProtected atPC handler _ (read_put _ .nextPC target))
    frame (.done _), frame⟩

structure Cursor (initial : Machine) (base : Address) (site : Fin 28) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some (sitePC base site)
  frame : Preserves initial s

theorem Cursor.compressed {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} {site : Fin 28} (start : Cursor initial base site s)
    (env : ReplayEnvironment mapping initial base context table) :
    (currentlyEnabled .Ext_Zca).run (prepared base site s) =
      .ok true (prepared base site s) :=
  (env.platform.profile _ (start.frame.trans (prepared_preserves base site s))).1

theorem Cursor.prepared_pc {initial s : Machine} {base : Address} {site : Fin 28}
    (start : Cursor initial base site s) :
    (prepared base site s).regs.get? .PC = some (sitePC base site) :=
  (read_put_other _ _ _ _ (by decide)).trans start.pc

theorem prepared_read (base : Address) (site : Fin 28) (s : Machine) (reg : Register)
    (distinct : reg ≠ .nextPC) :
    (prepared base site s).regs.get? reg = s.regs.get? reg :=
  read_put_other _ _ _ _ distinct

theorem written_read_next (base : Address) (site : Fin 28) (s : Machine) (reg : Register)
    (value : RegisterType reg) (distinct : reg ≠ .PC) :
    (writeAdvanced base site s reg value).regs.get? reg = some value := by
  unfold writeAdvanced
  rw [read_put_other _ _ _ _ distinct]
  exact read_put _ _ _

theorem written_read_other (base : Address) (site : Fin 28) (s : Machine) (dst reg : Register)
    (value : RegisterType dst) (pc : reg ≠ .PC) (nextPC : reg ≠ .nextPC) (other : reg ≠ dst) :
    (writeAdvanced base site s dst value).regs.get? reg = s.regs.get? reg := by
  unfold writeAdvanced
  rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ other, prepared_read _ _ _ _ nextPC]

theorem advanced_read (base : Address) (site : Fin 28) (s : Machine) (reg : Register)
    (pc : reg ≠ .PC) (nextPC : reg ≠ .nextPC) :
    (advanced base site s).regs.get? reg = s.regs.get? reg := by
  unfold advanced
  rw [read_put_other _ _ _ _ pc, prepared_read _ _ _ _ nextPC]

theorem branched_read (base : Address) (site : Fin 28) (s : Machine) (target : Address)
    (reg : Register) (pc : reg ≠ .PC) (nextPC : reg ≠ .nextPC) :
    (branchTo base site s target).regs.get? reg = s.regs.get? reg := by
  unfold branchTo
  rw [read_put_other _ _ _ _ pc, read_put_other _ _ _ _ nextPC, prepared_read _ _ _ _ nextPC]

theorem sequential_pc (base : Address) (source destination : Fin 28)
    (adjacent : (siteAt source).offset + (siteAt source).encoding.width = (siteAt destination).offset) :
    sequentialTarget base source = sitePC base destination := by
  rw [sequentialTarget, sitePC, sitePC, address_offset, adjacent]

theorem Cursor.written {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} {site next : Fin 28}
    (start : Cursor initial base site s) (env : ReplayEnvironment mapping initial base context table)
    (register : Register) (value : RegisterType register) (allowed : writable register = true)
    (notPC : .nextPC ≠ register)
    (adjacent : (siteAt site).offset + (siteAt site).encoding.width = (siteAt next).offset)
    (handler : (executeScalar (siteAt site).scalar).run (prepared base site s) =
      .ok (.Retire_Success ()) (put (prepared base site s) register value)) :
    let after := writeAdvanced base site s register value
    FramedReplay base s [observe base (siteAt site) s] after ∧ Cursor initial base next after := by
  obtain ⟨run, frame⟩ := write_advance_step env site start.frame start.pc register value allowed notPC handler
  have atPC := read_put (put (prepared base site s) register value) .PC (sequentialTarget base site)
  refine ⟨run, ?_, start.frame.trans frame⟩
  rw [← sequential_pc base site next adjacent]
  exact atPC

theorem Cursor.forwarded {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} {site next : Fin 28}
    (start : Cursor initial base site s) (env : ReplayEnvironment mapping initial base context table)
    (adjacent : (siteAt site).offset + (siteAt site).encoding.width = (siteAt next).offset)
    (handler : (executeScalar (siteAt site).scalar).run (prepared base site s) =
      .ok (.Retire_Success ()) (prepared base site s)) :
    FramedReplay base s [observe base (siteAt site) s] (advanced base site s) ∧
      Cursor initial base next (advanced base site s) := by
  obtain ⟨run, frame⟩ := advance_step env site start.frame start.pc handler
  have atPC := read_put (prepared base site s) .PC (sequentialTarget base site)
  refine ⟨run, ?_, start.frame.trans frame⟩
  rw [← sequential_pc base site next adjacent]
  exact atPC

theorem Cursor.branched {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} {site next : Fin 28}
    (start : Cursor initial base site s) (env : ReplayEnvironment mapping initial base context table)
    (handler : (executeScalar (siteAt site).scalar).run (prepared base site s) =
      .ok (.Retire_Success ()) (put (prepared base site s) .nextPC (sitePC base next))) :
    let after := branchTo base site s (sitePC base next)
    FramedReplay base s [observe base (siteAt site) s] after ∧ Cursor initial base next after := by
  obtain ⟨run, frame⟩ := branch_step env site start.frame start.pc (sitePC base next) handler
  exact ⟨run, read_put _ .PC _, start.frame.trans frame⟩

theorem Cursor.retired {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} {site : Fin 28}
    (start : Cursor initial base site s) (env : ReplayEnvironment mapping initial base context table)
    (target : Address) (handler : (executeScalar (siteAt site).scalar).run (prepared base site s) =
      .ok (.Retire_Success ()) (put (prepared base site s) .nextPC target)) :
    let after := branchTo base site s target
    FramedReplay base s [observe base (siteAt site) s] after ∧
      after.regs.get? .PC = some target := by
  obtain ⟨run, _⟩ := branch_step env site start.frame start.pc target handler
  exact ⟨run, read_put _ .PC _⟩

theorem read_vmem {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (same : Preserves initial s) (address : Address) (width : Nat)
    (accepted : width = 1 ∨ width = 8) (allowed : authorizes context table address width)
    (aligned : width = 8 → address.toNat % 8 = 0) :
    (vmem_read_addr (.Virtaddr address) width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping address width)) s := by
  obtain ⟨status, initialStatus, mprv⟩ := env.platform.status
  obtain ⟨mode, translated⟩ := env.platform.translation s same
  have atStatus := (same.registers .mstatus rfl).trans initialStatus
  have user := (same.registers .cur_privilege rfl).trans env.platform.user
  have naturalAlignment : address.toNat % width = 0 := by
    rcases accepted with rfl | rfl
    · exact Nat.mod_one _
    · exact aligned rfl
  have read := env.platform.dataRAM s same address width accepted naturalAlignment allowed
  rcases accepted with rfl | rfl
  · exact byte_vmem_from_RAM status mode atStatus mprv user translated read
  · exact double_vmem_from_RAM status mode atStatus mprv user translated (aligned rfl) read

theorem read_from_register {mapping : LinuxMapping} {initial s : Machine} {base : Address}
    {context table : Region} (env : ReplayEnvironment mapping initial base context table)
    (same : Preserves initial s) (register : regidx) (address offset : Address) (width : Nat)
    (reads : (rX_bits register).run s = .ok address s)
    (accepted : width = 1 ∨ width = 8)
    (allowed : authorizes context table (address + offset) width)
    (aligned : width = 8 → (address + offset).toNat % 8 = 0) :
    (vmem_read register offset width (.Load .Data) false false false).run s =
      .ok (.Ok (mappedBytes mapping (address + offset) width)) s := by
  have source : (get_transformed_data_addr register offset (.Load .Data) width).run s =
      .ok (.Ext_DataAddr_OK (.Virtaddr (address + offset))) s := by
    simp only [get_transformed_data_addr, ext_data_get_addr, run_bind, run_pure, reads,
      env.platform.addressUnmasked s same _ width accepted allowed]
  have mappedRead := read_vmem env same (address + offset) width accepted allowed aligned
  simp only [EStateM.run] at source mappedRead
  simp [vmem_read, SailME.run, PreSail.PreSailME.run, ExceptT.run, ExceptT.mk,
    ExceptT.bind, ExceptT.bindCont, ExceptT.pure, ExceptT.lift, liftM, MonadLiftT.monadLift,
    MonadLift.monadLift, Functor.map, EStateM.map, EStateM.run, bind, EStateM.bind,
    pure, EStateM.pure, source, mappedRead]

end Discv5.Model.NodeCount.RISCV64
