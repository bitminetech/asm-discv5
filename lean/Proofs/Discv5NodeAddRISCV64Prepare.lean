import Proofs.Discv5NodeAddRISCV64PrologueSafety
import Proofs.Discv5NodeAddRISCV64Register
import Proofs.Discv5NodeAddRISCV64Invoke
import Proofs.Discv5SetEndpointRISCV64ScalarFrame

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D LeanRV64D.Functions
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access observe word_regs)
open Discv5.SetEndpoint.RISCV64 (decodeGPR numberedReg regNumber assignGPR assignGPR_other)

set_option maxRecDepth 50000
set_option maxHeartbeats 1500000

private def movScratch : SiteIndex := ⟨14, by decide⟩
private def movEnr : SiteIndex := ⟨15, by decide⟩
private def movRecord : SiteIndex := ⟨16, by decide⟩
private def argEnr : SiteIndex := ⟨17, by decide⟩
private def argOutput : SiteIndex := ⟨18, by decide⟩
private def endpointSite : SiteIndex := ⟨19, by decide⟩

private theorem push_argument (p : Placement) (s : Machine) (base : Address) (n : Nat)
    (r : Register) (notPC : r ≠ .PC) (notNext : r ≠ .nextPC) (notStack : r ≠ .x2) :
    (pushState p s base n).regs.get? r = s.regs.get? r := by
  induction n with
  | zero => simp only [pushState, allocated, read_put_other _ _ _ _ notPC,
      read_put_other _ _ _ _ notNext, read_put_other _ _ _ _ notStack]
  | succ n ih => simp only [pushState, read_put_other _ _ _ _ notPC, word_regs,
      read_put_other _ _ _ _ notNext, ih]

theorem register_other (base : Address) (i : SiteIndex) (s : Machine)
    (dst : regidx) (value : Address) (r : Register) (notPC : r ≠ .PC) (notNext : r ≠ .nextPC)
    (notDst : r ≠ numberedReg (regNumber dst)) :
    (registerStep base i s dst value).regs.get? r = s.regs.get? r := by
  rw [registerStep, read_put_other _ _ _ _ notPC, assignGPR_other notDst,
    read_put_other _ _ _ _ notNext]

def endpointPrepare (p : Placement) (s : Machine) (base : Address) : Machine :=
  let start := pushState p s base 13
  let a := registerStep base movScratch start (.Regidx 26) (scratchBase s)
  let b := registerStep base movEnr a (.Regidx 9) (enrBase s)
  let c := registerStep base movRecord b (.Regidx 18) (recordBase s)
  let d := registerStep base argEnr c (.Regidx 10) (enrBase s)
  registerStep base argOutput d (.Regidx 11) ((endpointBuffer s).base)

def endpointEntered (p : Placement) (s : Machine) (base : Address) : Machine :=
  entered base .endpoint 38 (endpointPrepare p s base)

def quietEvent (base : Address) (i : SiteIndex) : Access :=
  observe (sitePC base i) (siteAt i) 0

def endpointPrologueTrace (p : Placement) (s : Machine) (base : Address) : List Access :=
  prologueTrace p s base 13 (by decide) ++
    [movScratch,movEnr,movRecord,argEnr,argOutput,endpointSite].map (quietEvent base)

theorem endpoint_prepared_exact {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    (∃ trace, (SafeReplay p s base s trace (endpointEntered p s base) ∧
      PeerReplay p s base s trace (endpointEntered p s base)) ∧ trace.length = 20 ∧
      trace = endpointPrologueTrace p s base) ∧
    Frame p s (endpointEntered p s base) ∧
    (endpointEntered p s base).regs.get? .PC = some (childPC base .endpoint) ∧
    (endpointEntered p s base).regs.get? .x1 = some (resumePC base 38) := by
  let start := pushState p s base 13
  let a := registerStep base movScratch start (.Regidx 26) (scratchBase s)
  let b := registerStep base movEnr a (.Regidx 9) (enrBase s)
  let c := registerStep base movRecord b (.Regidx 18) (recordBase s)
  let d := registerStep base argEnr c (.Regidx 10) (enrBase s)
  let e := endpointPrepare p s base
  have f0 := prologue_frame entry 13 (by decide)
  have fa : Frame p s a := register_frame f0 _ _ (by decide)
  have fb : Frame p s b := register_frame fa _ _ (by decide)
  have fc : Frame p s c := register_frame fb _ _ (by decide)
  have fd : Frame p s d := register_frame fc _ _ (by decide)
  have fe : Frame p s e := register_frame fd _ _ (by decide)
  have p0 : start.regs.get? .PC = some (sitePC base movScratch) := push_pc _ _ _ _
  have pa : a.regs.get? .PC = some (sitePC base movEnr) := by
    unfold a
    rw [register_pc]
    change some (base + 28#64 + 2#64) = some (base + 30#64)
    rw [BitVec.add_assoc]
    rfl
  have pb : b.regs.get? .PC = some (sitePC base movRecord) := by
    unfold b
    rw [register_pc]
    change some (base + 30#64 + 2#64) = some (base + 32#64)
    rw [BitVec.add_assoc]
    rfl
  have pc : c.regs.get? .PC = some (sitePC base argEnr) := by
    unfold c
    rw [register_pc]
    change some (base + 32#64 + 2#64) = some (base + 34#64)
    rw [BitVec.add_assoc]
    rfl
  have pd : d.regs.get? .PC = some (sitePC base argOutput) := by
    unfold d
    rw [register_pc]
    change some (base + 34#64 + 2#64) = some (base + 36#64)
    rw [BitVec.add_assoc]
    rfl
  have pe : e.regs.get? .PC = some (sitePC base endpointSite) := by
    unfold e endpointPrepare
    rw [register_pc]
    change some (base + 36#64 + 2#64) = some (base + 38#64)
    rw [BitVec.add_assoc]
    rfl
  have h0 : decodeGPR start (.Regidx 10) = some (scratchBase s) :=
    (push_argument p s base 13 .x10 (by decide) (by decide) (by decide)).trans entry.scratchReg
  have ha : decodeGPR a (.Regidx 11) = some (enrBase s) := by
    change a.regs.get? .x11 = _
    dsimp only [a]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact (push_argument p s base 13 .x11 (by decide) (by decide) (by decide)).trans entry.enrReg
  have hb : decodeGPR b (.Regidx 12) = some (recordBase s) := by
    change b.regs.get? .x12 = _
    dsimp only [a,b]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact (push_argument p s base 13 .x12 (by decide) (by decide) (by decide)).trans entry.recordReg
  have hc : decodeGPR c (.Regidx 9) = some (enrBase s) := by
    change c.regs.get? .x9 = _
    dsimp only [c]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    change (put (put (put a .nextPC (fallPC base movEnr)) .x9 (enrBase s)) .PC (fallPC base movEnr)).regs.get? .x9 = _
    rw [read_put_other _ _ _ _ (by decide), read_put]
  have hd : decodeGPR d (.Regidx 2) = some (localStack s).base := by
    change d.regs.get? .x2 = _
    dsimp only [a,b,c,d]
    rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    exact push_sp p s base 13
  have ta := move_register entry f0 movScratch p0 (.Regidx 10) (.Regidx 26) _ rfl h0
  have tb := move_register entry fa movEnr pa (.Regidx 11) (.Regidx 9) _ rfl ha
  have tc := move_register entry fb movRecord pb (.Regidx 12) (.Regidx 18) _ rfl hb
  have td := move_register entry fc argEnr pc (.Regidx 9) (.Regidx 10) _ rfl hc
  have te := add_register_immediate entry fd argOutput pd (.Regidx 2) (.Regidx 11) 112 _ rfl hd
  obtain ⟨call, frame, atEntry, link, _⟩ := invoke entry fe endpointSite pe .endpoint (-1878) rfl rfl rfl
  have startSP : start.regs.get? .x2 = some (localStack s).base := push_sp p s base 13
  have aSP : a.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans startSP
  have bSP : b.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans aSP
  have cSP : c.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans bSP
  have dSP : d.regs.get? .x2 = some (localStack s).base := hd
  have eSP : e.regs.get? .x2 = some (localStack s).base :=
    (register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)).trans dSP
  have enteredSP : (endpointEntered p s base).regs.get? .x2 = some (localStack s).base := by
    unfold endpointEntered entered
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide)]
    exact eSP
  have setup := SafeReplay.callerLocal entry movScratch f0 startSP p0 rfl rfl ta
    (SafeReplay.callerLocal entry movEnr fa aSP pa rfl rfl tb
      (SafeReplay.callerLocal entry movRecord fb bSP pb rfl rfl tc
        (SafeReplay.callerLocal entry argEnr fc cSP pc rfl rfl td
          (SafeReplay.callerLocal entry argOutput fd dSP pd rfl rfl te
            (SafeReplay.callerLocal entry endpointSite fe eSP pe rfl rfl call (.done ⟨stack_at_depth entry (n := 144) (by decide) enteredSP,frame⟩))))))
  have peers := PeerReplay.callerLocal entry movScratch f0 p0 rfl rfl ta
    (PeerReplay.callerLocal entry movEnr fa pa rfl rfl tb
      (PeerReplay.callerLocal entry movRecord fb pb rfl rfl tc
        (PeerReplay.callerLocal entry argEnr fc pc rfl rfl td
          (PeerReplay.callerLocal entry argOutput fd pd rfl rfl te
            (PeerReplay.callerLocal entry endpointSite fe pe rfl rfl call (.done _))))))
  obtain ⟨prologue, prologuePeers⟩ := prologue_safe entry 13 (by decide)
  exact ⟨⟨_, ⟨prologue.append setup,prologuePeers.append peers⟩,by
    rw [List.length_append,prologue_length]
    rfl,rfl⟩, frame, atEntry, link⟩

theorem endpoint_prepared {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    (∃ trace, (SafeReplay p s base s trace (endpointEntered p s base) ∧
      PeerReplay p s base s trace (endpointEntered p s base)) ∧ trace.length = 20) ∧
    Frame p s (endpointEntered p s base) ∧
    (endpointEntered p s base).regs.get? .PC = some (childPC base .endpoint) ∧
    (endpointEntered p s base).regs.get? .x1 = some (resumePC base 38) := by
  obtain ⟨⟨trace,safety,length,_⟩,rest⟩ := endpoint_prepared_exact entry
  exact ⟨⟨trace,safety,length⟩,rest⟩

theorem endpoint_registers {p : Placement} {s : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) :
    let t := endpointEntered p s base
    t.regs.get? .x2 = some (localStack s).base ∧
    t.regs.get? .x9 = some (enrBase s) ∧
    t.regs.get? .x10 = some (enrBase s) ∧
    t.regs.get? .x11 = some (endpointBuffer s).base ∧
    t.regs.get? .x12 = some (recordBase s) ∧
    t.regs.get? .x18 = some (recordBase s) ∧
    t.regs.get? .x26 = some (scratchBase s) := by
  simp only [endpointEntered, entered, endpointPrepare]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [register_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]
    first
    | exact push_sp p s base 13
    | exact (push_argument p s base 13 .x12 (by decide) (by decide) (by decide)).trans entry.recordReg
    | rw [registerStep, read_put_other _ _ _ _ (by decide)]
      simp [assignGPR, regNumber, numberedReg, read_put]

theorem endpoint_entered_memory (p : Placement) (s : Machine) (base : Address) :
    (endpointEntered p s base).mem = (pushState p s base 13).mem := by
  have mem (t : Machine) : (entered base .endpoint 38 t).mem = t.mem := rfl
  simp only [endpointEntered, mem, endpointPrepare, register_memory]

theorem endpoint_temporary (p : Placement) (s : Machine) (base : Address) (r : Register)
    (reg : r = .x13 ∨ r = .x14) :
    (endpointEntered p s base).regs.get? r = s.regs.get? r := by
  rcases reg with rfl | rfl <;>
    simp only [endpointEntered, entered, endpointPrepare] <;>
    rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide),
      read_put_other _ _ _ _ (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      register_other _ _ _ _ _ _ (by decide) (by decide) (by decide),
      push_argument _ _ _ _ _ (by decide) (by decide) (by decide)]

end Discv5.NodeAdd.RISCV64
