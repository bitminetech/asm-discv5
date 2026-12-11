import ImportedProofs.Discv5HashRISCV64.Children

namespace Discv5.Hash.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (memoryBytes32)
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM (RAMFrame)
set_option maxHeartbeats 2400000
set_option maxRecDepth 1000000
deriving instance DecidableEq for Target
attribute [local irreducible] restored saveLocations

structure HashReturn (start final : CPU) (expected : Nat × Crypto.Reference.Digest) : Prop where
  returns : final.pc = start.reg 1
  sp : final.reg 2 = start.reg 2
  saved : ∀ u ∈ saveLocations, u.1 ≠ 0 → final.reg u.1 = start.reg u.1
  status : final.reg 10 = BitVec.ofNat 64 expected.1
  digest : memoryBytes32 final.mem (start.reg 12) = expected.2.map UInt8.toBitVec

theorem restore_status (linked : LinkedImage) (s : CPU) : (restored linked s).reg 10 = s.reg 10 := by
  rw [restore_words_then_return]
  have noStatus : ∀ u ∈ saveLocations, u.1 ≠ (10 : Reg) := by decide +kernel
  have preserved (l : List (Reg × Nat)) (input : CPU)
      (keep : ∀ u ∈ l, u.1 ≠ (10 : Reg)) :
      (l.foldl (restoreRegister (s.reg 2) s.mem) input).reg 10 = input.reg 10 := by
    induction l generalizing input with
    | nil => rfl
    | cons hd tl ih =>
      rw [List.foldl_cons,ih _ (fun u hu => keep u (List.mem_cons_of_mem _ hu))]
      simp only [restoreRegister,reg_advance,reg_put,if_neg (show (10 : Reg) ≠ 0 from by decide),
        if_neg (Ne.symm (keep hd List.mem_cons_self))]
  have result : (((⟨.addi 2 2 448,2⟩ : Instruction).step
      (saveLocations.foldl (restoreRegister (s.reg 2) s.mem) s))).reg 10 = s.reg 10 := by
    simp (config := {decide := true}) only [Instruction.step,reg_advance,reg_put,if_false]
    exact preserved _ _ noStatus
  exact result

def restoreEntrance (kind : Target) (s : CPU) : CPU :=
  if kind = .sha then (⟨.jump 6,2⟩ : Instruction).step s else s

theorem restore_entrance_memory (kind : Target) (s : CPU) : (restoreEntrance kind s).mem = s.mem := by
  cases kind <;> rfl

theorem restore_entrance_registers (kind : Target) (s : CPU) (r : Reg) :
    (restoreEntrance kind s).reg r = s.reg r := by cases kind <;> rfl

theorem restore_entrance_peer {linked : LinkedImage} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {initial s : CPU} {entered m : RegisterMachine} {kind : Target}
    (branch : kind = .sha ∨ kind = .keccak)
    (platform : PeerPlatform layout ordinary entered initial)
    (input : VirtualState layout m s) (system : SystemRegistersAgree entered m)
    (metadata : RAMFrame ordinary entered m) (permissions : SamePermission initial s)
    (pc : s.pc = resumePC linked kind)
    (code : WrapperLoaded linked (wrappedAddress linked) s.mem)
    (executable : s.mem.canExec (wrappedAddress linked) 104 = true)
    (peer : Option (PeerWrite layout ordinary)) :
    ∃ out,
      (if kind = .sha then ScheduledLocal layout ordinary linked (wrappedAddress linked) m [peer] [siteAt linked 29]
        (resumeObservation linked .sha) out else out = m) ∧
      VirtualState layout out (restoreEntrance kind s) ∧
      SystemRegistersAgree entered out ∧ RAMFrame ordinary entered out ∧
      (restoreEntrance kind s).pc = wrappedAddress linked + 72#64 := by
  rcases branch with rfl | rfl
  · obtain ⟨out,trace,view,sys,frame,pos,_,_⟩ :=
      sha_resume_peer platform input system metadata permissions pc code executable peer
    exact ⟨out,trace,view,sys,frame,pos⟩
  · refine ⟨m,rfl,input,system,metadata,?_⟩
    cases linked <;> exact pc

theorem hash_tail_run {linked : LinkedImage} {layout : TranslatedMemory} {ordinary : Addr → Prop}
    {initial child raw : CPU} {entered m : RegisterMachine} {kind : Target}
    {footprint : ChildFootprint} {expected : Nat × Crypto.Reference.Digest}
    (branch : kind = .sha ∨ kind = .keccak)
    (platform : PeerPlatform layout ordinary entered initial)
    (input : VirtualState layout m raw) (system : SystemRegistersAgree entered m)
    (metadata : RAMFrame ordinary entered m) (permissions : SamePermission initial child)
    (executable : initial.mem.canExec (wrappedAddress linked) 104 = true)
    (geometry : PrefixGeometry initial) (returnEven : (initial.reg 1).toNat % 2 = 0)
    (link : child.reg 1 = resumePC linked kind)
    (stack : child.reg 2 = wrapperFrame initial) (output : child.reg 11 = initial.reg 12)
    (live : OuterLive linked initial child footprint) (answer : ChildResult child raw footprint expected)
    (resumePeer : Option (PeerWrite layout ordinary))
    (restorePeers : List (Option (PeerWrite layout ordinary)))
    (ticks : restorePeers.length = (restoreBlock linked).length) (last : Option (PeerWrite layout ordinary)) :
    let s := restoreEntrance kind raw
    ∃ ready mid final,
      (if kind = .sha then ScheduledLocal layout ordinary linked (wrappedAddress linked) m [resumePeer] [siteAt linked 29]
        (resumeObservation linked .sha) ready else ready = m) ∧
      ScheduledLocal layout ordinary linked (wrappedAddress linked) ready restorePeers (restoreBlock linked)
        (restoreObservation linked initial) mid ∧
      ScheduledLocal layout ordinary linked (wrappedAddress linked) mid [last] [siteAt linked 45]
        (retObservation linked) final ∧
      VirtualState layout final (restored linked s) ∧
      SystemRegistersAgree entered final ∧ RAMFrame ordinary entered final ∧
      HashReturn initial (restored linked s) expected ∧
      (restored linked s).mem = raw.mem := by
  let s := restoreEntrance kind raw
  obtain ⟨code,slots,granted⟩ := answer.preserves_live live
  have access : SamePermission initial raw := fun a => (permissions a).trans (answer.permissions a)
  have rawExec := retained_exec access _ _ executable
  obtain ⟨ready,jump,view,sys,frame,pc⟩ :=
    restore_entrance_peer branch platform input system metadata access (answer.returns.trans link) code rawExec resumePeer
  have memory : s.mem = raw.mem := restore_entrance_memory kind raw
  have savedSP : s.reg 2 = wrapperFrame initial :=
    (restore_entrance_registers kind raw 2).trans (answer.stack.trans stack)
  have continuation : SamePermission initial s := fun a => by
    rw [memory]
    exact access a
  have read : ∀ u ∈ saveLocations, s.mem.canRead (s.reg 2 + BitVec.ofNat 64 u.2) 8 = true := by
    intro u hu
    rw [memory,savedSP]
    exact granted u hu
  obtain ⟨mid,final,path,ret,done,stable,framed,returns,sp,saved,keeps⟩ :=
    restore_peer_run platform view sys frame continuation pc
      (memory.symm ▸ code) (memory.symm ▸ rawExec) savedSP geometry returnEven
      (memory.symm ▸ slots) read restorePeers ticks last
  have status := (restore_status linked s).trans ((restore_entrance_registers kind raw 10).trans answer.status)
  have sameMem := keeps.trans memory
  have digest : memoryBytes32 (restored linked s).mem (initial.reg 12) = expected.2.map UInt8.toBitVec := by
    rw [sameMem,← output]
    exact answer.digest
  exact ⟨ready,mid,final,jump,path,ret,done,stable,framed,⟨returns,sp,saved,status,digest⟩,sameMem⟩

end Discv5.Hash.RISCV64
