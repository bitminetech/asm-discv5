import ImportedProofs.Discv5ENRDecode.X86ZeroEntry

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Discv5.Zero.X86_64 (Entry Granted Completed Observation kept)

structure Cleared (base : Val) (layout : LinkLayout) (a : Authority) (s t : Cpu)
    (events : List Observation) : Prop where
  replay : LinkedReplay (family base layout) a s (clearPrefixTrace layout s) (clearCall base layout s)
  entry : Entry (clearGrants a) (clearCall base layout s)
  complete : Completed (clearCall base layout s) t events
  granted : ∀ e ∈ events, Granted (clearGrants a) (clearCall base layout s) e
  length : events.length = 3213
  live : t.ms = none
  pc : t.rip = base + 55#64
  stack : t.regs.get .rsp = s.regs.get .rsp - 104#64
  forward : t.flags.df = false
  input : t.regs.get .rbx = s.regs.get .rdi
  scratch : t.regs.get .rbp = s.regs.get .rsi
  output : t.regs.get .r12 = s.regs.get .rdx
  memory : ∀ p, t.mem.read p = Discv5.Zero.reference
    (clearCall base layout s).mem.read (s.regs.get .rdx) 3208 p

variable {base : Val} {layout : LinkLayout} {a : Authority} {s t : Cpu}

set_option maxHeartbeats 2000000 in
theorem ClearRights.clear (h : ClearRights base layout a s)
    (fits : 10240 ≤ (s.mem.readSize .q (s.regs.get .rsi)).toNat) :
    ∃ t events, Cleared base layout a s t events := by
  let c := clearCall base layout s
  have enter := h.entry fits
  obtain ⟨t, events, complete, live, length⟩ :=
    (X86_64.discv5_zero.equal.termination (clearGrants a) c enter).1
  have content := X86_64.discv5_zero.equal.reference (clearGrants a) c t events enter complete
  have abi := X86_64.discv5_zero.equal.abi (clearGrants a) c t events enter complete
  have safety := X86_64.discv5_zero.equal.memorySafety (clearGrants a) c t events enter complete
  have dst : c.regs.rdi = s.regs.get .rdx := (entry_effect s h.live).output
  have n : c.regs.rsi.toNat = 3208 := rfl
  have sp : c.regs.rsp = callSlot s := h.toEntryRights.clear_stack
  have regs := entry_effect s h.live
  refine ⟨t, events, h.setup fits, enter, complete, safety.1, ?_, live,
    abi.2.2.trans (clear_link base layout s), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [length, n]
  · change t.regs.rsp = _
    rw [abi.2.1, sp, callSlot]
    bv_omega
  · have df := congrArg (fun u : Cpu => u.flags.df) abi.1
    exact df.trans enter.forward
  · have r := congrArg (fun u : Cpu => u.regs.rbx) abi.1
    exact r.trans regs.input
  · have r := congrArg (fun u : Cpu => u.regs.rbp) abi.1
    exact r.trans regs.scratch
  · have r := congrArg (fun u : Cpu => u.regs.r12) abi.1
    exact r.trans regs.output
  · intro p
    simpa only [dst, n] using content.2 p

theorem Cleared.byte {events} (run : Cleared base layout a s t events)
    (p : Val) (inside : (clearOutput s).Contains p) : t.mem.read p = 0 := by
  rw [run.memory, Discv5.Zero.reference]
  exact if_pos inside

theorem Cleared.outside {events} (run : Cleared base layout a s t events)
    (p : Val) (outside : ¬ (clearOutput s).Contains p) :
    t.mem.read p = (clearCall base layout s).mem.read p := by
  rw [run.memory, Discv5.Zero.reference]
  exact if_neg outside

end Discv5.ENRDecode.X86_64
