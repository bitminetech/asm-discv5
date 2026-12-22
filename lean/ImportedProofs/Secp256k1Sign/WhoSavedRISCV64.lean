import ImportedProofs.Secp256k1Sign.WhoCheckedRISCV64
import ImportedProofs.Secp256k1Sign.WhoGuard
import ImportedProofs.Secp256k1Sign.WhoStopRISCV64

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

open Discv5.Init.RISCV64.KeyCall (CallIn Environment Return fullStack outputArea)
open Discv5.PacketEncode (SameBytes)

variable {j : Nat} {a : DrawSpace} {link : Hash.RISCV64.LinkedImage} {tr : List Access}
    {y v w : RegisterMachine}
attribute [local irreducible] keyContext publicKey ephemeral

open Discv5.Random.RISCV64 (entered wholeFrame counterRegion outputRegion remaining entry_registers)
open Discv5.RecordChange.RISCV64 (StackSaved)

theorem Launch.outside_saved (o : Opening layout p r.link r.initial m i) {b : Nat} (hb : b < 104) :
    ¬held i (frameSP r.initial + BitVec.ofNat 64 b) :=
  fun hit => (o.outside _ (.inl hit)).1 _ hb rfl

theorem Drawn.saved {u : CPU} {l : LinkLayout}
    (h : Drawn p a link l s i j u m n tr t) (q : Addr) (off : ¬held i q)
    {b : Nat} (hb : b < 104) (loc : q = frameSP s + BitVec.ofNat 64 b) :
    (publicEntry l s t).mem.read8 q = u.mem.read8 q := by
  obtain ⟨_,_,mem⟩ := h.next.point h.pc l
  obtain ⟨cursor,_,buf⟩ := outside_held h.start.valid off
  have call := h.start.site
  have reg := entry_registers link u
  have root : (entered link u).reg 9 = i.layout.state := reg.2.1.trans call.source
  have toBuf : (entered link u).reg 18 = (Sample.key.region i).base := reg.2.2.1.trans call.dest
  have bytes : remaining (entered link u) = Sample.key.size := by
    unfold remaining
    rw [show (entered link u).reg 19#5 = u.reg 12 from reg.2.2.2.1,call.len]
  have dest : outputRegion (entered link u) = Sample.key.region i := by
    unfold outputRegion
    rw [toBuf,bytes]
    rfl
  have pos : counterRegion (entered link u) = i.layout.cursor := by
    unfold counterRegion
    rw [root]
    rfl
  have stack : (entered link u).reg 2 = frameSP s - 208 := by
    exact reg.1.trans (congrArg (· - 208) call.stack)
  change (publicEntry l s t).mem.read8 q = _
  rw [show (publicEntry l s t).mem = t.mem from mem]
  apply h.effect.frame
  · rw [wholeFrame,stack,BitVec.sub_sub,loc]
    exact below_saved (frameSP s) 688 b (by omega)
  · rw [pos]; exact cursor
  · rw [dest]; exact buf .key

theorem saved_pc {s t : CPU} (h : StackSaved s t) (addr : Addr) :
    StackSaved s {t with pc := addr} :=
  ⟨h.frame,h.gp,h.tp⟩

theorem preserve_slots {d : Runtime layout ordinary} {i : Input} {prev : CPU}
    {last : RegisterMachine} {out : CPU × RegisterMachine}
    (done : Checked d i j out last) (saved : StackSaved d.initial prev)
    (same : ∀ b < 104, out.1.mem.read8 (frameSP d.initial + BitVec.ofNat 64 b) =
      prev.mem.read8 (frameSP d.initial + BitVec.ofNat 64 b)) :
    StackSaved d.initial (afterKeyTest d i out.1) :=
  saved_pc (s := d.initial) (t := out.1)
    ⟨fun b hb => (same b hb).trans (saved.frame b hb),done.ret.gp,done.ret.tp⟩
    (d.initial.pc + if (publicKey (ephemeral i)).isSome then 110 else 510)

theorem PointCall.saved {ev out base policy} {c : CallIn base policy}
    {env : Environment c} {l : LinkLayout} (point : PointCall l s i j c.cpu)
    (key : Return c env (keyContext i) out ev) (valid : i.layout.Valid i.send)
    (b : Nat) (hb : b < 104) (free : ¬held i (frameSP s + BitVec.ofNat 64 b)) :
    out.1.mem.read8 (frameSP s + BitVec.ofNat 64 b) = c.cpu.mem.read8 (frameSP s + BitVec.ofNat 64 b) := by
  have area : outputArea c.cpu = pointArea i := by rw [outputArea,point.output]; rfl
  apply Crypto.ARM64.Imported.read8_of_cell
  apply key.post.frame
  · rw [fullStack,point.stack]
    exact below_saved (frameSP s) 1392 b (by omega)
  · rw [area]; exact (outside_held valid free).2.1

theorem ReadyKey.saved {ev out} (h : ReadyKey r p a link i j m n z y v w xs tr)
    (c : PointPort r i n v w) (key : Return c.call c.env (keyContext i) out ev)
    {last} (done : Checked r i j out last) : StackSaved r.initial (afterKeyTest r i out.1) := by
  have o := h.before.before.grant.opening
  have gate := h.before.before.lookup.gate
  have point : PointCall r.link r.initial i j c.call.cpu := by
    rw [c.rights.cpu]
    exact h.draw.call
  apply preserve_slots done gate.saved
  intro b hb
  let q := frameSP r.initial + BitVec.ofNat 64 b
  have free : ¬held i q := Launch.outside_saved (r := r) o hb
  have same := point.saved key o.valid b hb free
  rw [c.rights.cpu] at same
  have old : (scalarEntry r i n).mem = (decisionState r i n).mem :=
    (gate.draw h.before.wait r.link).2.2
  exact same.trans ((h.draw.saved q free hb rfl).trans
    (congrArg (fun m : Memory => m.read8 q) old))

theorem KeyRun.saved {ev out last} (h : KeyRun r p a link i j ev out last) :
    StackSaved r.initial (afterKeyTest r i out.1) := by
  cases h with
  | done ready port ran checked => exact ready.saved port ran checked

end Discv5.OnWhoareyou.RISCV64
