import ImportedProofs.Secp256k1Sign.WhoVirtualRISCV64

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

open Discv5.Random.RISCV64 (WrapperEffect)
variable {a : DrawSpace} {link : Hash.RISCV64.LinkedImage} {tr : List Access}

structure DrawMapping (layout : TranslatedMemory) (p : Placement) (a : DrawSpace) : Prop where
  observed : ∀ q, a.seen q → layout.observed q
  mapped : ∀ q, a.seen q → layout.backing q = p.physical q
  aliases : ∀ q, layout.observed q → a.owned (layout.backing q) → a.seen q

theorem DrawMapping.view (g : DrawMapping layout p a) (reg : RegistersAgree n t) :
    VirtualState (translation p a.seen a.owned) n (projection layout n s) := by
  have v : VirtualState layout n (projection layout n s) := mapped_projection reg
  refine ⟨v.regs,?_⟩
  intro q h
  have ram := v.ram q (g.observed q h)
  rw [g.mapped q h] at ram
  exact ram

theorem DrawMapping.effect (g : DrawMapping layout p a) (v : VirtualState layout m s)
    (entry : Boundary (translation p a.seen a.owned) a.ordinary a.copy link s m)
    (run : ExactRun (translation p a.seen a.owned) a.ordinary a.copy link s m
      (List.replicate (ticks link s) none) tr n)
    (res : WrapperEffect link s t) (view : VirtualState (translation p a.seen a.owned) n t) :
    WrapperEffect link s (projection layout n s) := by
  have w : VirtualState (translation p a.seen a.owned) n (projection layout n s) := g.view view.regs
  have same (q : Addr) (seen : a.seen q) : (projection layout n s).mem.read8 q = t.mem.read8 q :=
    (w.ram q seen).symm.trans (view.ram q seen)
  have reg (q : Reg) : (projection layout n s).reg q = t.reg q :=
    Option.some.inj ((w.regs.gprs q).symm.trans (view.regs.gprs q))
  refine ⟨(Option.some.inj (w.regs.pc.symm.trans view.regs.pc)).trans res.ret,
    (reg _).trans res.stack,fun slot hit ne => (reg _).trans (res.abi slot hit ne),
    ?_,fun j hj => (same _ (entry.output _ hj)).trans (res.output j hj),?_⟩
  · refine Eq.trans (PacketEncode.read64_agrees ?_) res.counter
    exact fun j hj => same _ (entry.counter ⟨j,hj⟩)
  · intro q stack count out
    by_cases seen : a.seen q
    · exact (same q seen).trans (res.frame q stack count out)
    · have ram : RAMFrame a.owned m n := run.native.physical (fun _ hit => hit) (by
        intro peer mem
        simp at mem)
      exact project_unchanged v ram q (fun obs owned => seen (g.aliases q obs owned))

variable {j : Nat} {l : LinkLayout} {u : CPU}

theorem Drawn.rebase (h : Drawn p a link l s i j u m n tr t)
    (g : DrawMapping layout p a) (v : VirtualState layout m u) :
    Drawn p a link l s i j u m n tr (projection layout n u) := by
  have grant := h.start.grant
  have effect := g.effect v grant.entry h.draw.1 h.effect h.view
  have view : VirtualState (translation p a.seen a.owned) n (projection layout n u) :=
    g.view h.view.regs
  obtain ⟨active,pc⟩ := h.start.site.after grant.entry.entry.view.regs view.regs h.draw.2.2.2.2.1
  obtain ⟨_,call,mem⟩ := active.point pc l
  refine ⟨h.start,h.draw,effect,view,active,pc,call,?_⟩
  intro q seen
  exact (congrArg (fun m : Memory => m.read8 q) mem).trans (view.ram q (grant.visible q seen)).symm

end Discv5.OnWhoareyou.RISCV64
