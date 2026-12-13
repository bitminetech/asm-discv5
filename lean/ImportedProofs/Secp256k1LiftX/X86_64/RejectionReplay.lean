import ImportedProofs.Secp256k1LiftX.X86_64.WrapperReplay
import ImportedProofs.Secp256k1LiftX.X86_64.Reject

namespace Discv5.Imported.Secp256k1LiftX.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.P256.PointLoad.X86_64 (modulusWordsAt)
open Crypto.Kzg.FrFromDigest (digestWords)
open Crypto.X86_64 (byteView Event)
open Crypto.P256.PointLoad.X86_64 (parentTrace)

def tagTrace (s : Cpu) : List Event :=
  parentTrace enterCode s ++ parentTrace tagCode (execute enterCode s)

def coordinateTrace (s : Cpu) : List Event :=
  tagTrace s ++ parentTrace coordinateCode (tagged s)

def malformedTrace (s : Cpu) : List Event := tagTrace s ++ parentTrace leaveCode (tagged s)
def rangeTrace (s : Cpu) : List Event := coordinateTrace s ++ parentTrace leaveCode (checked s)

structure EntryCode (s : Cpu) (a : Authority) : Prop where
  image : loaded instructions s.rip s
  executable : CodeAuthority instructions s.rip a

private theorem EntryCode.after {s t : Cpu} {a : Authority} {events}
    (code : EntryCode s a) (path : LinkedReplay (family s.rip) a s events t) :
    loaded instructions s.rip t :=
  path.keeps_code ⟨code.executable.code, code.executable.separate⟩ code.image

private theorem tag_frame {s : Cpu} {a : Authority}
    (code : EntryCode s a) (live : s.ms = none) (near : canonical (s.rip + 0x234#64) = true)
    (prologue : DataGrants a enterCode s) (tag : DataGrants a tagCode (execute enterCode s)) :
    LinkedReplay (family s.rip) a s (tagTrace s) (tagged s) ∧ (tagged s).ms = none := by
  let entered := execute enterCode s
  have before := enter_effect s live
  have branch : canonical (entered.rip + 529#64) = true := by
    rw [show entered.rip = _ from before.pc, BitVec.add_assoc]
    exact near
  obtain ⟨_, _, _, _, _, alive⟩ := tag_dispatch entered before.live branch
  have pc : s.rip = s.rip + BitVec.ofNat 64 0 := (BitVec.add_zero _).symm
  have first := path_replay_exact wrapper_checks.1 pc code.image code.executable prologue before.live
  have image := code.after first
  have tagPath := path_replay_exact wrapper_checks.2.1 before.pc image code.executable tag alive
  exact ⟨first.append tagPath, alive⟩

theorem malformed_tag_replay {s : Cpu} {a : Authority}
    (code : EntryCode s a) (live : s.ms = none) (target : canonical (returnPC s) = true)
    (near : canonical (s.rip + 0x234#64) = true)
    (prologue : DataGrants a enterCode s) (tag : DataGrants a tagCode (execute enterCode s))
    (epilogue : DataGrants a leaveCode (tagged s))
    (inputSeparate : 48 ≤ (s.regs.get .rsi - savedBase s).toNat) (invalid : ¬ recognizedTag (tagByte s)) :
    LinkedReplay (family s.rip) a s (malformedTrace s) (execute leaveCode (tagged s)) ∧
      Rejected s (execute leaveCode (tagged s)) := by
  obtain ⟨before, _⟩ := tag_frame code live near prologue tag
  obtain ⟨pc, result⟩ := invalid_tag s live target near inputSeparate invalid
  have leaveChecked : checkPath 0x234 leaveCode = true := by decide +kernel
  have last := path_replay_exact leaveChecked pc (code.after before) code.executable epilogue result.live
  exact ⟨before.append last, result⟩

theorem out_of_range_replay {s : Cpu} {a : Authority}
    (code : EntryCode s a) (live : s.ms = none) (target : canonical (returnPC s) = true)
    (near : canonical (s.rip + 0x234#64) = true)
    (prologue : DataGrants a enterCode s) (tag : DataGrants a tagCode (execute enterCode s))
    (coordinate : DataGrants a coordinateCode (tagged s)) (epilogue : DataGrants a leaveCode (checked s))
    (inputSeparate : 48 ≤ (s.regs.get .rsi - savedBase s).toNat) (recognized : recognizedTag (tagByte s))
    (outside : (modulusWordsAt (tagged s)).value ≤
      (digestWords (byteView (tagged s).mem) ((tagged s).regs.get .rbp + 1#64)).value) :
    LinkedReplay (family s.rip) a s (rangeTrace s) (execute leaveCode (checked s)) ∧
      Rejected s (execute leaveCode (checked s)) := by
  obtain ⟨before, active⟩ := tag_frame code live near prologue tag
  obtain ⟨pc, exit, result⟩ := invalid_range s live target near inputSeparate recognized outside
  have destination : canonical ((tagged s).rip + 510#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact near
  obtain ⟨_, _, _, _, _, _, _, _, alive⟩ := coordinate_dispatch (tagged s) active destination
  have parse := path_replay_exact wrapper_checks.2.2.1 pc (code.after before) code.executable coordinate alive
  have head := before.append parse
  have leaveChecked : checkPath 0x234 leaveCode = true := by decide +kernel
  have last := path_replay_exact leaveChecked exit (code.after head) code.executable epilogue result.live
  exact ⟨head.append last, result⟩

end Discv5.Imported.Secp256k1LiftX.X86_64
