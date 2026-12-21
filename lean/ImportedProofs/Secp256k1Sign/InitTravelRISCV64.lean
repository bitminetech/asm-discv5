import ImportedProofs.Secp256k1Sign.InitTrailRISCV64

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
variable {q : Boot g label a} {xs : History} {ys : Callees}

open Discv5.RISCV64.LinuxRAM (RAMFrame)

def Reached (q : Boot g label a) (xs : History) (ys : Callees) (s : CPU) :=
  ∃ m, Trail q xs ys s m

/-- The loader supplies physical translation and data access rights at the
    actual block entries. The caller may interleave peer writes between steps. -/
structure Platform (q : Boot g label a) where
  ram : ∀ {xs ys s m}, Trail q xs ys s m → PeerPlatform p.layout p.ordinary m s
  data : ∀ {xs ys s r}, Reached q xs ys s → Located p q.cpu a s r → AccessAt f s r
  peer : Block → Nat → Option (PeerWrite p.layout p.ordinary)

theorem Reached.start (q : Boot g label a) : Reached q [] [] q.cpu := ⟨_,.start⟩

theorem Reached.step (h : Reached q xs ys s) (platform : Platform q)
    (r : Block) (loc : Located p q.cpu a s r) (isLocal : r.edge = none) :
    Reached q (xs ++ [(r,s)]) ys (runBlock s a r) := by
  have rights := platform.data h loc
  obtain ⟨m,prior⟩ := h
  obtain ⟨view,loaded⟩ := prior.state
  have path := loc.execute loaded rights isLocal
  let code := block p.link (cap4 a) (cap6 a) r
  let ticks := List.ofFn (fun i : Fin code.length => platform.peer r i.val)
  obtain ⟨n,run,mapped,system,frame⟩ := path.scheduled (platform.ram prior) view
    (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) ticks (by simp [ticks,code])
  have seen : events p.link a s r = RecordBuild.RISCV64.wrapperObservations s code := by
    cases r <;> first | rfl | contradiction
  have actual : localSchedule p a s m r n := by
    unfold localSchedule
    rw [seen]
    exact ⟨⟨system,frame,run.nativeEffects⟩,ticks,run⟩
  exact ⟨n,.localStep prior loc isLocal rights actual mapped (path.resident loaded).1⟩

theorem Reached.jump (h : Reached q xs ys s) (platform : Platform q)
    (pos : At f s (site e)) : ∃ n, Gate q xs ys s e n := by
  obtain ⟨m,prior⟩ := h
  obtain ⟨view,loaded⟩ := prior.state
  have pc : s.pc = f.base + BitVec.ofNat 64 (callSite p.link e).offset := by rw [location];exact pos.pc
  obtain ⟨even,fetch,bits⟩ := loaded.instructions _ (member p.link e)
  rw [← pc] at even fetch bits
  obtain ⟨n,run,state,system,frame,effects,covered⟩ := scheduled p.link e f.base (platform.ram prior)
    pc bits view (fun _ _ => rfl) (fun _ => rfl) (RAMFrame.refl _ _) fetch even
    (q.aligned e) (platform.peer (.call e) 0)
  exact ⟨n,pos,⟨m,prior,⟨system,frame,
    (Discv5.Reseed.RISCV64.applyPeer_effects _ _).trans effects⟩,⟨_,run⟩,covered⟩,state⟩

theorem Gate.loaded (h : Gate q xs ys s e m) : Installed p.link f.base s := by
  obtain ⟨_,prior,_⟩ := h.before
  exact prior.state.2

theorem Gate.release {z} (h : Gate q xs ys s e m) (run : Child g label a s e m z t n)
    (mapped : VirtualState p.layout n t) (rights : KeepsX p s t)
    (text : ∀ i < size p, t.mem.read8 (f.base + BitVec.ofNat 64 i) =
      s.mem.read8 (f.base + BitVec.ofNat 64 i)) :
    Reached q (xs ++ [(.call e,s)]) (ys ++ [z]) t :=
  ⟨n,h.finish run mapped (h.loaded.active
    (fun i hi => by rw [rights i hi];exact h.loaded.executable i hi) text)⟩

end Discv5.Init.RISCV64
