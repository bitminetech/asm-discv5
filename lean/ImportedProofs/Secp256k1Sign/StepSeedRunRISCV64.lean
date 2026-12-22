import ImportedProofs.Secp256k1Sign.StepSeedCallRISCV64

namespace Discv5.Step.RISCV64

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (ordinary checkedOp)

set_option maxRecDepth 35000
set_option maxHeartbeats 10000000

open Discv5.Reseed.RISCV64 (WrapperFetchPermission)

variable {l : LinkLayout} {base : Word} {s t : CPU} {i : Input}

open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open LeanRV64D

theorem BeforeReseed.commit (h : BeforeReseed base s t (now s))
    (src : ClockInput s.mem (s.reg 9) (s.reg 18) i)
    (apart : SeedSpace (s.reg 9) (s.reg 18) (s.reg 20)) {es : List Event} (ok : i.check = .ready es)
    (code : Installed l base t)
    {layout ordinary entered initial m p which}
    (platform : PeerPlatform layout ordinary entered initial)
    (view : VirtualState layout m t) (sys : SystemRegistersAgree entered m)
    (perms : SamePermission initial t) (ram : RAMFrame ordinary entered m)
    (aligned : Sail.BitVec.access (base + relative l .reseed) 0 = 0#1)
    (peer : Option (PeerWrite layout ordinary))
    (entry : ∀ n, PeerLocalPath layout ordinary m [peer] [(callSite l .reseed).instr] n →
      VirtualState layout n (seedEntry l base t) → SystemRegistersAgree m n → RAMFrame ordinary m n →
      Reseeding.Entry layout ordinary p which (base + relative l .reseed) (seedEntry l base t) n)
    (plan : ReseedSchedule layout ordinary) :
    let a := Discv5.Step.start i es
    Discv5.Step.prepare i = some a ∧ now s = a.now ∧
    (∀ b ∈ fetches l .reseed base, b.Within layout.observed) ∧
    ∃ n tr out final, PeerLocalPath layout ordinary m [peer] [(callSite l .reseed).instr] n ∧
      VirtualState layout n (seedEntry l base t) ∧ NativeEffects (applyPeer m peer) n ∧
      Reseeding.Return layout ordinary p which (base + relative l .reseed)
        (seedEntry l base t) n i plan tr out final ∧ out.pc = base+426 ∧
      physicalDigest layout (s.reg 9+112) final = a.key.map UInt8.toBitVec := by
  obtain ⟨input,time⟩ := h.payload (l := l) src apart es
  obtain ⟨even,exec,bits⟩ := h.fetch code
  have sitePC : t.pc = base + BitVec.ofNat 64 (callSite l .reseed).offset := by
    rw [location];exact h.pc
  obtain ⟨n,path,seen,system,frame,effects,allowed⟩ :=
    scheduled l .reseed base platform sitePC bits view sys perms ram exec even aligned peer
  obtain ⟨tr,u,final,r⟩ := Reseeding.run (entry n path seen system frame) input plan
  refine ⟨by rw [Discv5.Step.prepare,ok],time,allowed,n,tr,u,final,path,seen,effects,r,?_,?_⟩
  · rw [r.pc]
    simp [seedEntry,entryState,CPU.reg,CPU.put,CPU.advance,h.pc,BitVec.add_assoc]
  · have digest := r.digest
    have state : (seedEntry l base t).reg 10 = t.reg 10 := by
      simp [seedEntry,entryState,CPU.put,CPU.reg]
    rw [Discv5.Reseed.RISCV64.key,state,h.state] at digest
    exact digest

end Discv5.Step.RISCV64
