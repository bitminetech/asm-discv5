import ImportedProofs.Secp256k1Sign.InitChildRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (PeerPlatform VirtualState PeerWrite PeerLocalPath)
open Discv5.RecordChange.RISCV64 (Projected projection)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)

set_option maxRecDepth 57000
set_option maxHeartbeats 4900000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel}
    {s t u v : CPU} {a b : Config} {m n : RegisterMachine} {d : Fn} {e : Edge}

structure Boot (g : TablePlan p) (label : SeedLabel) (a : Config) where
  cpu : CPU
  native : RegisterMachine
  view : VirtualState p.layout native cpu
  code : Installed p.link f.base cpu
  aligned : ∀ e, Sail.BitVec.access (f.base + relative p.link e) 0 = 0#1
  access : Resources g label cpu a
  text : TextLoans g label cpu a

abbrev History := List (Block × CPU)
abbrev Callees := List CalleeTrace

open Discv5.Reseed.RISCV64 (NativeEffects)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

structure Preserved (ordinary : Addr → Prop) (m n : RegisterMachine) : Prop where
  system : SystemRegistersAgree m n
  frame : RAMFrame ordinary m n
  effects : NativeEffects m n

def localSchedule (p : LeafPlan f) (a : Config) (s : CPU) (m : RegisterMachine) (r : Block)
    (n : RegisterMachine) :=
  Preserved p.ordinary m n ∧
  ∃ ticks, ScheduledLocal p.layout p.ordinary p.link f.base m ticks (block p.link (cap4 a) (cap6 a) r)
    (events p.link a s r) n

def jumpSchedule (p : LeafPlan f) (m : RegisterMachine) (e : Edge) (n : RegisterMachine) :=
  Preserved p.ordinary m n ∧
  (∃ tick, PeerLocalPath p.layout p.ordinary m [tick] [(callSite p.link e).instr] n) ∧
    ∀ op ∈ fetches p.link e f.base, op.Within p.layout.observed

inductive Trail (q : Boot g label a) : History → Callees → CPU → RegisterMachine → Prop where
  | start : Trail q [] [] q.cpu q.native
  | localStep {xs ys s m n r}
      (prior : Trail q xs ys s m) (loc : Located p q.cpu a s r) (isLocal : r.edge = none)
      (rights : AccessAt f s r)
      (ran : localSchedule p a s m r n)
      (view : VirtualState p.layout n (runBlock s a r))
      (code : Installed p.link f.base (runBlock s a r)) :
      Trail q (xs ++ [(r,s)]) ys (runBlock s a r) n
  | call {xs ys s m e entry child t n}
      (prior : Trail q xs ys s m) (sitePC : At f s (site e))
      (jump : jumpSchedule p m e entry)
      (entered : VirtualState p.layout entry (invoke p.link f e s))
      (ran : Child g label a s e entry child t n)
      (view : VirtualState p.layout n t) (code : Installed p.link f.base t) :
      Trail q (xs ++ [(.call e,s)]) (ys ++ [child]) t n

variable {q : Boot g label a} {xs : History} {ys : Callees}

theorem Trail.state (h : Trail q xs ys s m) :
    VirtualState p.layout m s ∧ Installed p.link f.base s := by
  cases h with
  | start => exact ⟨q.view,q.code⟩
  | localStep _ _ _ _ _ view code | call _ _ _ _ _ view code => exact ⟨view,code⟩

structure Gate (q : Boot g label a) (xs : History) (ys : Callees) (s : CPU) (e : Edge)
    (entry : RegisterMachine) : Prop where
  sitePC : At f s (site e)
  before : ∃ m, Trail q xs ys s m ∧ jumpSchedule p m e entry
  view : VirtualState p.layout entry (invoke p.link f e s)

theorem Gate.finish {z} (h : Gate q xs ys s e m)
    (ran : Child g label a s e m z t n)
    (view : VirtualState p.layout n t) (code : Installed p.link f.base t) :
    Trail q (xs ++ [(.call e,s)]) (ys ++ [z]) t n := by
  obtain ⟨_,prior,jump⟩ := h.before
  exact .call prior h.sitePC jump h.view ran view code

end Discv5.Init.RISCV64
