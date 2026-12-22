import ImportedProofs.Secp256k1Sign.WhoContextRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeProjectionRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.MsgFinish.RISCV64 (layout)
open Discv5.PacketEncode.RISCV64 (ramView translation)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Reseed.RISCV64 (VirtualState)
open Discv5.RecordChange.RISCV64 (projection Projected copy_projection)

set_option maxRecDepth 38000
set_option maxHeartbeats 2900000

variable {s t u v : CPU} {i k : Input} {j : Nat} {l : LinkLayout} {d : Party}
    {p : Placement} {m n r : RegisterMachine}

structure PartySpace where
  seen : Addr → Prop
  owned : Addr → Prop

variable {a b : PartySpace}

structure IdentityStart (p : Placement) (a : PartySpace) (l : LinkLayout) (s : CPU)
    (i : Input) (j : Nat) (d : Party) (u : CPU) (m : RegisterMachine) : Prop where
  call : PartyCall l s i j d u
  loan : Loan i j
  view : VirtualState (translation p a.seen a.owned) m u
  grant : Copy.RISCV64.Entry (layout p) (target l s.pc d.edge) m
  visible : ∀ x, held i x → a.seen x
  unique : ∀ x, held i x → ∀ y, (d.dst i).Contains y → p.physical x = p.physical y → x = y

noncomputable def afterID (p : Placement) (a : PartySpace) (u : CPU) (n : RegisterMachine) :=
  projection (translation p a.seen a.owned) n u

structure IdentityRun (p : Placement) (a : PartySpace) (l : LinkLayout) (s : CPU)
    (i : Input) (j : Nat) (d : Party) (u : CPU) (m n : RegisterMachine)
    (tr : List Copy.RISCV64.Access) : Prop where
  start : IdentityStart p a l s i j d u m
  ran : Copy.RISCV64.Call (target l s.pc d.edge) m n tr
  projected : Projected (translation p a.seen a.owned) p.ordinary m n u
  next : Active s i j (afterID p a u n)
  pc : (afterID p a u n).pc = s.pc + BitVec.ofNat 64 (callOffset d.edge + 4)
  cursor : (afterID p a u n).reg 10 = (d.dst i).base + 32
  moved : Move i u.mem (afterID p a u n).mem (d.dst i) (d.src i j)

theorem IdentityStart.run {tr} (h : IdentityStart p a l s i j d u m)
    (path : Copy.RISCV64.Call (target l s.pc d.edge) m n tr) :
    IdentityRun p a l s i j d u m n tr := by
  have mapped := copy_projection h.grant path h.view
  obtain ⟨active,pc,cursor,moved⟩ := h.call.leave h.loan h.view.regs mapped.mapped.regs h.grant path h.unique
  refine ⟨h,path,mapped,active,pc,cursor,?_⟩
  have transport : Move i u.mem (ramView p n) (d.dst i) (d.src i j) :=
    d.enter h.loan moved (fun x hx => h.view.ram x (h.visible x hx))
  exact transport.exit (d.room h.loan).1 (fun x hx => (mapped.mapped.ram x (h.visible x hx)).symm)

theorem IdentityStart.pair (x : IdentityStart p a l s i j d u m)
    (y : IdentityStart p b l t k j d v r)
    (pc : s.pc = t.pc) (sp : frameSP s = frameSP t) (pub : SearchPublic i k) :
    ∃ z z' tr, IdentityRun p a l s i j d u m z tr ∧ IdentityRun p b l t k j d v r z' tr ∧
      tr.length = 226 := by
  have same := x.call.same y.call pc sp pub x.view.regs y.view.regs
  have other := y.grant
  rw [← pc] at other
  obtain ⟨z,z',tr,left,right,_,_,length⟩ := copy_pair x.grant other same
  rw [pc] at right
  have count := (x.call.args x.view.regs).2.2.1
  change tr.length = 7 * (Copy.RISCV64.count m).toNat + 2 at length
  rw [count] at length
  exact ⟨z,z',tr,x.run left,y.run right,length⟩

def idArgs (d : Party) (v : CPU) :=
  (show List Instruction from match d with | .initiator => copyLocalArgs | .recipient => copyRemoteArgs).foldl
    (fun q op => op.step q) v

def idEntry (l : LinkLayout) (s : CPU) (d : Party) (v : CPU) :=
  entryState l d.edge s.pc (idArgs d v)

def deriveEntry (l : LinkLayout) (s v : CPU) :=
  entryState l .derive s.pc (deriveArgs.foldl (fun q op => op.step q) v)

theorem IdentityRun.parties {pt : Vector UInt8 33} {z tr xs}
    (h : Active s i j v) (ip : v.pc = s.pc + 110)
    (first : IdentityRun p a l s i j .initiator u m n tr)
    (second : IdentityRun p b l s i j .recipient t r z xs)
    (one : u = idEntry l s .initiator v)
    (two : t = idEntry l s .recipient (afterID p a u n))
    (valid : i.layout.Valid i.send) (w : waiting i = some j)
    (inputs : Ready i j pt v.mem) (state : Consumed i v.mem) :
    let y := afterID p b t z
    let next := deriveEntry l s y
    DeriveCall l s i j next ∧ Prepared i j pt next.mem := by
  obtain ⟨_,_,mem⟩ := h.local_id ip l
  obtain ⟨_,_,mem'⟩ := first.next.remote_id first.pc first.cursor l
  have prior : u.mem = v.mem := (congrArg CPU.mem one).trans mem
  have mid : t.mem = (afterID p a u n).mem := (congrArg CPU.mem two).trans mem'
  have left := first.moved
  have right := second.moved
  rw [prior] at left
  rw [mid] at right
  obtain ⟨_,call,last⟩ := second.next.derive second.pc l
  exact ⟨call,inputs.prepared valid w state left right (fun q _ =>
    congrArg (fun m : Memory => m.read8 q) last)⟩

end Discv5.OnWhoareyou.RISCV64
