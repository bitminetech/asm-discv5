import ImportedProofs.Secp256k1Sign.StepSaveRowsX86_64

namespace Discv5.Step.X86_64

open X86
open Zero.ARM64 (Within)
open Crypto.X86_64 (byteView byteView_read byteView_read64)

set_option maxRecDepth 50000
set_option maxHeartbeats 6200000

variable {l : LinkLayout} {base : Word} {s t : Cpu}

variable {i : Input} {es : List Event} {P : Word → Prop}

open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants)
open EthLibPacket.Networking.Discv5 (NodeId)

variable {b : Stream} {p n : Nat} {e : Event} {node : NodeId} {sp work : Word} {A : Crypto.Baseline.Authority}

open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (localAccesses)

variable {K L : Word → Prop} {j : Input}

def openingRows (stack scratch events : Word) (size : Nat) : ReadRows :=
  saveRows stack ++ [some [⟨false,scratch,8⟩],some []] ++
    if size < 65536 then [] else [some [⟨false,events + 8,8⟩],some [],some [⟨false,events + 16,8⟩],some [],some [⟨true,stack-72,8⟩],some [⟨true,stack-72+8,8⟩]]

def openingData (s : Cpu) (i : Input) :=
  cursorData prepare s ++ cursorData scratchTest (opened s) ++
    if i.scratch < 65536 then [] else cursorData rangeCode (testedScratch s)

theorem Permit.opening (a : Permit P L K l A base s i) :
    openingData s i = openingRows (s.regs.rsp) s.regs.rcx s.regs.rdx i.scratch := by
  have f : Opened s (opened s) := open_frame s a.entry.live
  have scratch : (opened s).regs.r13 = s.regs.rcx := f.scratch
  have event : (opened s).regs.r12 = s.regs.rdx := f.events
  have test : (testedScratch s).regs = (opened s).regs := a.entry.fetch.2.2.1
  have stack : (opened s).regs.rsp = s.regs.rsp - 72 := f.stack
  rw [openingData,openingRows,save_rows a.entry,scratch_data,scratch]
  split
  · rfl
  · rw [range_data _ a.entry.fetch.2.2.2.1,test,event,stack]

theorem PublicCall.opening (pub : PublicCall s t i j)
    (a : Permit P L K l A base s i) {Q M R} (d : Permit Q M R l A base t j) :
    openingData s i = openingData t j := by
  rw [a.opening,d.opening,pub.stack,pub.scratch,pub.events,pub.request.scratch]

theorem Permit.output_at_scan (a : Permit P L K l A base s i)
    (_space : 65536 ≤ i.scratch) :
    (scanning s).regs.r14 = s.regs.r8 := by
  have f : Opened s (opened s) := open_frame s a.entry.live
  have test := a.entry.fetch.2.2.1
  have r : Range (testedScratch s) (scanning s) := range_effect _ a.entry.fetch.2.2.2.1
  rw [r.args,test]
  exact f.actions

end Discv5.Step.X86_64
