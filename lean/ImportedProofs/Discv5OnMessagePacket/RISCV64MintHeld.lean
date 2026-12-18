import ImportedProofs.Discv5OnMessagePacket.RISCV64MintEntry
import ImportedProofs.Discv5OnMessagePacket.MintKeep

namespace Discv5.ChallengeNew.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Baseline (Region)
open Discv5.Hash.RISCV64 (LinkedImage)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.NodeFind (slotCount slotSize)

open OnMessagePacket (mint_loans mint_read MintRead MintWrite childArea stack_slice
  challengeSlot challenge_slot ChallengeView afterProbe)
open OnMessagePacket.RISCV64 (Arguments reply_args)
open SendMessage (Layout)

set_option maxRecDepth 36000
set_option maxHeartbeats 2300000

open OnMessagePacket (MintKeep callSP saveDepth retained_outside Retained)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open PacketEncode.RISCV64 (ramView)

theorem mint_held {t : RegisterMachine} {layout : TranslatedMemory} {ordinary : Addr → Prop} {p : Placement}
    {copy : Discv5.Copy.RISCV64.Placement} {store : Discv5.StoreBE.RISCV64.Placement}
    {linked : LinkedImage} {s : CPU} {m : RegisterMachine}
    {l : Layout} {i : OnMessagePacket.Input} {j : Nat} {source : SendMessage.Input}
    (valid : l.Valid source) (arch : l.isa = .riscv64)
    (args : Arguments l.scratch.base (challengeSlot l j).base m .create)
    (data : ChallengeView l i (afterProbe i) (Discv5.PacketEncode.RISCV64.ramView p m))
    (native : VirtualState layout m s)
    (ptr : (s.reg 2) = l.sp - 112#64)
    (host : PacketHost l layout ordinary p copy store linked s m)
    (seen : ∀ q, Retained l q → layout.observed q)
    (frame : RAMFrame layout.owned m t) :
    MintKeep l j (ramView p m) (ramView p t) := by
  obtain ⟨work,selected⟩ := reply_args (.inl rfl) args native
  have state : cpuRoot s = l.state := by
    have word := mapped_word_eq (p := p) native host.mapping (s.reg 10 + 8#64) (by
      intro k hk
      apply host.observes
      refine ⟨rootLoan s,?_,?_⟩
      · simp only [readLoans,dataLoans,List.mem_append,List.mem_cons]
        exact .inl (.inl (.inl (.inl trivial)))
      · rw [rootLoan,work]
        have ok := (OnMessagePacket.challenge_areas valid).2.2.2.2.1.1
        exact Crypto.ARM64.Imported.caller_region_contains_offset _ ok k hk)
    rw [cpuRoot,← word,work,← Discv5.PacketEncode.RISCV64.view_word]
    exact data.state
  have write (q : Addr) (h : InLoans (writeLoans s) q) :
      MintWrite l j (childArea (s.reg 2) 800) q := by
    obtain ⟨span,mem,hit⟩ := h
    simp only [writeLoans,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl
    · exact .inl hit
    · rw [slot,selected] at hit
      exact .inr (.inl hit)
    · rw [counter,state] at hit
      exact .inr (.inr hit)
  have base : (s.reg 2) = callSP l := by
    rw [ptr]
    simp [callSP,saveDepth,Layout.linkBytes,PacketEncode.Frame.linkSize,arch]
  intro q h cell count
  have skip : ¬MintWrite l j (childArea (s.reg 2) 800) q := by
    rintro (st|out|ct)
    · exact retained_outside valid (depth := 800) (by decide) base h st
    · exact cell out
    · exact count ct
  have safe : ¬layout.owned (p.physical q) := by
    intro own
    obtain ⟨a,out,eq⟩ := host.ownedOnly _ own
    have same := host.unique a out q (seen _ h) ((host.mapping q).symm.trans eq.symm)
    exact skip (same.symm ▸ write a out)
  exact congrArg (fun z => Option.getD z 0) (frame _ safe)

end Discv5.ChallengeNew.RISCV64
