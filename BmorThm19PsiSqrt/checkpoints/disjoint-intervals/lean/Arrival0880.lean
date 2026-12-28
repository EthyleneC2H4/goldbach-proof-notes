import Arrival0720
import Arc0880

namespace G018Weave
open G018Wheel
noncomputable section

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem runs18 : FullSheets 720 V18 := by
  unfold V18
  refine full_cons (chart 720 seeds58 (by decide) b0720_1 b0720_7 b0720_11 b0720_13 b0720_17 b0720_19 b0720_23 b0720_29).property ?_
  refine full_cons (chart 721 seeds58 (by decide) b0721_1 b0721_7 b0721_11 b0721_13 b0721_17 b0721_19 b0721_23 b0721_29).property ?_
  refine full_cons (chart 722 seeds59 (by decide) b0722_1 b0722_7 b0722_11 b0722_13 b0722_17 b0722_19 b0722_23 b0722_29).property ?_
  refine full_cons (chart 723 seeds59 (by decide) b0723_1 b0723_7 b0723_11 b0723_13 b0723_17 b0723_19 b0723_23 b0723_29).property ?_
  refine full_cons (chart 724 seeds59 (by decide) b0724_1 b0724_7 b0724_11 b0724_13 b0724_17 b0724_19 b0724_23 b0724_29).property ?_
  refine full_cons (chart 725 seeds59 (by decide) b0725_1 b0725_7 b0725_11 b0725_13 b0725_17 b0725_19 b0725_23 b0725_29).property ?_
  refine full_cons (chart 726 seeds59 (by decide) b0726_1 b0726_7 b0726_11 b0726_13 b0726_17 b0726_19 b0726_23 b0726_29).property ?_
  refine full_cons (chart 727 seeds59 (by decide) b0727_1 b0727_7 b0727_11 b0727_13 b0727_17 b0727_19 b0727_23 b0727_29).property ?_
  refine full_cons (chart 728 seeds59 (by decide) b0728_1 b0728_7 b0728_11 b0728_13 b0728_17 b0728_19 b0728_23 b0728_29).property ?_
  refine full_cons (chart 729 seeds59 (by decide) b0729_1 b0729_7 b0729_11 b0729_13 b0729_17 b0729_19 b0729_23 b0729_29).property ?_
  refine full_cons (chart 730 seeds59 (by decide) b0730_1 b0730_7 b0730_11 b0730_13 b0730_17 b0730_19 b0730_23 b0730_29).property ?_
  refine full_cons (chart 731 seeds59 (by decide) b0731_1 b0731_7 b0731_11 b0731_13 b0731_17 b0731_19 b0731_23 b0731_29).property ?_
  refine full_cons (chart 732 seeds59 (by decide) b0732_1 b0732_7 b0732_11 b0732_13 b0732_17 b0732_19 b0732_23 b0732_29).property ?_
  refine full_cons (chart 733 seeds59 (by decide) b0733_1 b0733_7 b0733_11 b0733_13 b0733_17 b0733_19 b0733_23 b0733_29).property ?_
  refine full_cons (chart 734 seeds59 (by decide) b0734_1 b0734_7 b0734_11 b0734_13 b0734_17 b0734_19 b0734_23 b0734_29).property ?_
  refine full_cons (chart 735 seeds59 (by decide) b0735_1 b0735_7 b0735_11 b0735_13 b0735_17 b0735_19 b0735_23 b0735_29).property ?_
  refine full_cons (chart 736 seeds59 (by decide) b0736_1 b0736_7 b0736_11 b0736_13 b0736_17 b0736_19 b0736_23 b0736_29).property ?_
  refine full_cons (chart 737 seeds59 (by decide) b0737_1 b0737_7 b0737_11 b0737_13 b0737_17 b0737_19 b0737_23 b0737_29).property ?_
  refine full_cons (chart 738 seeds59 (by decide) b0738_1 b0738_7 b0738_11 b0738_13 b0738_17 b0738_19 b0738_23 b0738_29).property ?_
  refine full_cons (chart 739 seeds59 (by decide) b0739_1 b0739_7 b0739_11 b0739_13 b0739_17 b0739_19 b0739_23 b0739_29).property ?_
  refine full_cons (chart 740 seeds59 (by decide) b0740_1 b0740_7 b0740_11 b0740_13 b0740_17 b0740_19 b0740_23 b0740_29).property ?_
  refine full_cons (chart 741 seeds59 (by decide) b0741_1 b0741_7 b0741_11 b0741_13 b0741_17 b0741_19 b0741_23 b0741_29).property ?_
  refine full_cons (chart 742 seeds59 (by decide) b0742_1 b0742_7 b0742_11 b0742_13 b0742_17 b0742_19 b0742_23 b0742_29).property ?_
  refine full_cons (chart 743 seeds59 (by decide) b0743_1 b0743_7 b0743_11 b0743_13 b0743_17 b0743_19 b0743_23 b0743_29).property ?_
  refine full_cons (chart 744 seeds59 (by decide) b0744_1 b0744_7 b0744_11 b0744_13 b0744_17 b0744_19 b0744_23 b0744_29).property ?_
  refine full_cons (chart 745 seeds59 (by decide) b0745_1 b0745_7 b0745_11 b0745_13 b0745_17 b0745_19 b0745_23 b0745_29).property ?_
  refine full_cons (chart 746 seeds59 (by decide) b0746_1 b0746_7 b0746_11 b0746_13 b0746_17 b0746_19 b0746_23 b0746_29).property ?_
  refine full_cons (chart 747 seeds59 (by decide) b0747_1 b0747_7 b0747_11 b0747_13 b0747_17 b0747_19 b0747_23 b0747_29).property ?_
  refine full_cons (chart 748 seeds59 (by decide) b0748_1 b0748_7 b0748_11 b0748_13 b0748_17 b0748_19 b0748_23 b0748_29).property ?_
  refine full_cons (chart 749 seeds59 (by decide) b0749_1 b0749_7 b0749_11 b0749_13 b0749_17 b0749_19 b0749_23 b0749_29).property ?_
  refine full_cons (chart 750 seeds60 (by decide) b0750_1 b0750_7 b0750_11 b0750_13 b0750_17 b0750_19 b0750_23 b0750_29).property ?_
  refine full_cons (chart 751 seeds60 (by decide) b0751_1 b0751_7 b0751_11 b0751_13 b0751_17 b0751_19 b0751_23 b0751_29).property ?_
  refine full_cons (chart 752 seeds60 (by decide) b0752_1 b0752_7 b0752_11 b0752_13 b0752_17 b0752_19 b0752_23 b0752_29).property ?_
  refine full_cons (chart 753 seeds60 (by decide) b0753_1 b0753_7 b0753_11 b0753_13 b0753_17 b0753_19 b0753_23 b0753_29).property ?_
  refine full_cons (chart 754 seeds60 (by decide) b0754_1 b0754_7 b0754_11 b0754_13 b0754_17 b0754_19 b0754_23 b0754_29).property ?_
  refine full_cons (chart 755 seeds60 (by decide) b0755_1 b0755_7 b0755_11 b0755_13 b0755_17 b0755_19 b0755_23 b0755_29).property ?_
  refine full_cons (chart 756 seeds60 (by decide) b0756_1 b0756_7 b0756_11 b0756_13 b0756_17 b0756_19 b0756_23 b0756_29).property ?_
  refine full_cons (chart 757 seeds60 (by decide) b0757_1 b0757_7 b0757_11 b0757_13 b0757_17 b0757_19 b0757_23 b0757_29).property ?_
  refine full_cons (chart 758 seeds60 (by decide) b0758_1 b0758_7 b0758_11 b0758_13 b0758_17 b0758_19 b0758_23 b0758_29).property ?_
  refine full_cons (chart 759 seeds60 (by decide) b0759_1 b0759_7 b0759_11 b0759_13 b0759_17 b0759_19 b0759_23 b0759_29).property ?_
  trivial

theorem go760 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 720 s)
    (z : Across0760 c s) : Valid c 760 z.out :=
  segment hc runs18 (by decide) hs z

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem runs19 : FullSheets 760 V19 := by
  unfold V19
  refine full_cons (chart 760 seeds60 (by decide) b0760_1 b0760_7 b0760_11 b0760_13 b0760_17 b0760_19 b0760_23 b0760_29).property ?_
  refine full_cons (chart 761 seeds60 (by decide) b0761_1 b0761_7 b0761_11 b0761_13 b0761_17 b0761_19 b0761_23 b0761_29).property ?_
  refine full_cons (chart 762 seeds60 (by decide) b0762_1 b0762_7 b0762_11 b0762_13 b0762_17 b0762_19 b0762_23 b0762_29).property ?_
  refine full_cons (chart 763 seeds60 (by decide) b0763_1 b0763_7 b0763_11 b0763_13 b0763_17 b0763_19 b0763_23 b0763_29).property ?_
  refine full_cons (chart 764 seeds60 (by decide) b0764_1 b0764_7 b0764_11 b0764_13 b0764_17 b0764_19 b0764_23 b0764_29).property ?_
  refine full_cons (chart 765 seeds60 (by decide) b0765_1 b0765_7 b0765_11 b0765_13 b0765_17 b0765_19 b0765_23 b0765_29).property ?_
  refine full_cons (chart 766 seeds60 (by decide) b0766_1 b0766_7 b0766_11 b0766_13 b0766_17 b0766_19 b0766_23 b0766_29).property ?_
  refine full_cons (chart 767 seeds60 (by decide) b0767_1 b0767_7 b0767_11 b0767_13 b0767_17 b0767_19 b0767_23 b0767_29).property ?_
  refine full_cons (chart 768 seeds60 (by decide) b0768_1 b0768_7 b0768_11 b0768_13 b0768_17 b0768_19 b0768_23 b0768_29).property ?_
  refine full_cons (chart 769 seeds60 (by decide) b0769_1 b0769_7 b0769_11 b0769_13 b0769_17 b0769_19 b0769_23 b0769_29).property ?_
  refine full_cons (chart 770 seeds60 (by decide) b0770_1 b0770_7 b0770_11 b0770_13 b0770_17 b0770_19 b0770_23 b0770_29).property ?_
  refine full_cons (chart 771 seeds60 (by decide) b0771_1 b0771_7 b0771_11 b0771_13 b0771_17 b0771_19 b0771_23 b0771_29).property ?_
  refine full_cons (chart 772 seeds60 (by decide) b0772_1 b0772_7 b0772_11 b0772_13 b0772_17 b0772_19 b0772_23 b0772_29).property ?_
  refine full_cons (chart 773 seeds60 (by decide) b0773_1 b0773_7 b0773_11 b0773_13 b0773_17 b0773_19 b0773_23 b0773_29).property ?_
  refine full_cons (chart 774 seeds60 (by decide) b0774_1 b0774_7 b0774_11 b0774_13 b0774_17 b0774_19 b0774_23 b0774_29).property ?_
  refine full_cons (chart 775 seeds60 (by decide) b0775_1 b0775_7 b0775_11 b0775_13 b0775_17 b0775_19 b0775_23 b0775_29).property ?_
  refine full_cons (chart 776 seeds60 (by decide) b0776_1 b0776_7 b0776_11 b0776_13 b0776_17 b0776_19 b0776_23 b0776_29).property ?_
  refine full_cons (chart 777 seeds60 (by decide) b0777_1 b0777_7 b0777_11 b0777_13 b0777_17 b0777_19 b0777_23 b0777_29).property ?_
  refine full_cons (chart 778 seeds61 (by decide) b0778_1 b0778_7 b0778_11 b0778_13 b0778_17 b0778_19 b0778_23 b0778_29).property ?_
  refine full_cons (chart 779 seeds61 (by decide) b0779_1 b0779_7 b0779_11 b0779_13 b0779_17 b0779_19 b0779_23 b0779_29).property ?_
  refine full_cons (chart 780 seeds61 (by decide) b0780_1 b0780_7 b0780_11 b0780_13 b0780_17 b0780_19 b0780_23 b0780_29).property ?_
  refine full_cons (chart 781 seeds61 (by decide) b0781_1 b0781_7 b0781_11 b0781_13 b0781_17 b0781_19 b0781_23 b0781_29).property ?_
  refine full_cons (chart 782 seeds61 (by decide) b0782_1 b0782_7 b0782_11 b0782_13 b0782_17 b0782_19 b0782_23 b0782_29).property ?_
  refine full_cons (chart 783 seeds61 (by decide) b0783_1 b0783_7 b0783_11 b0783_13 b0783_17 b0783_19 b0783_23 b0783_29).property ?_
  refine full_cons (chart 784 seeds61 (by decide) b0784_1 b0784_7 b0784_11 b0784_13 b0784_17 b0784_19 b0784_23 b0784_29).property ?_
  refine full_cons (chart 785 seeds61 (by decide) b0785_1 b0785_7 b0785_11 b0785_13 b0785_17 b0785_19 b0785_23 b0785_29).property ?_
  refine full_cons (chart 786 seeds61 (by decide) b0786_1 b0786_7 b0786_11 b0786_13 b0786_17 b0786_19 b0786_23 b0786_29).property ?_
  refine full_cons (chart 787 seeds61 (by decide) b0787_1 b0787_7 b0787_11 b0787_13 b0787_17 b0787_19 b0787_23 b0787_29).property ?_
  refine full_cons (chart 788 seeds61 (by decide) b0788_1 b0788_7 b0788_11 b0788_13 b0788_17 b0788_19 b0788_23 b0788_29).property ?_
  refine full_cons (chart 789 seeds61 (by decide) b0789_1 b0789_7 b0789_11 b0789_13 b0789_17 b0789_19 b0789_23 b0789_29).property ?_
  refine full_cons (chart 790 seeds61 (by decide) b0790_1 b0790_7 b0790_11 b0790_13 b0790_17 b0790_19 b0790_23 b0790_29).property ?_
  refine full_cons (chart 791 seeds61 (by decide) b0791_1 b0791_7 b0791_11 b0791_13 b0791_17 b0791_19 b0791_23 b0791_29).property ?_
  refine full_cons (chart 792 seeds61 (by decide) b0792_1 b0792_7 b0792_11 b0792_13 b0792_17 b0792_19 b0792_23 b0792_29).property ?_
  refine full_cons (chart 793 seeds61 (by decide) b0793_1 b0793_7 b0793_11 b0793_13 b0793_17 b0793_19 b0793_23 b0793_29).property ?_
  refine full_cons (chart 794 seeds61 (by decide) b0794_1 b0794_7 b0794_11 b0794_13 b0794_17 b0794_19 b0794_23 b0794_29).property ?_
  refine full_cons (chart 795 seeds61 (by decide) b0795_1 b0795_7 b0795_11 b0795_13 b0795_17 b0795_19 b0795_23 b0795_29).property ?_
  refine full_cons (chart 796 seeds61 (by decide) b0796_1 b0796_7 b0796_11 b0796_13 b0796_17 b0796_19 b0796_23 b0796_29).property ?_
  refine full_cons (chart 797 seeds61 (by decide) b0797_1 b0797_7 b0797_11 b0797_13 b0797_17 b0797_19 b0797_23 b0797_29).property ?_
  refine full_cons (chart 798 seeds61 (by decide) b0798_1 b0798_7 b0798_11 b0798_13 b0798_17 b0798_19 b0798_23 b0798_29).property ?_
  refine full_cons (chart 799 seeds61 (by decide) b0799_1 b0799_7 b0799_11 b0799_13 b0799_17 b0799_19 b0799_23 b0799_29).property ?_
  trivial

theorem go800 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 760 s)
    (z : Across0800 c s) : Valid c 800 z.out :=
  segment hc runs19 (by decide) hs z

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem runs20 : FullSheets 800 V20 := by
  unfold V20
  refine full_cons (chart 800 seeds61 (by decide) b0800_1 b0800_7 b0800_11 b0800_13 b0800_17 b0800_19 b0800_23 b0800_29).property ?_
  refine full_cons (chart 801 seeds61 (by decide) b0801_1 b0801_7 b0801_11 b0801_13 b0801_17 b0801_19 b0801_23 b0801_29).property ?_
  refine full_cons (chart 802 seeds61 (by decide) b0802_1 b0802_7 b0802_11 b0802_13 b0802_17 b0802_19 b0802_23 b0802_29).property ?_
  refine full_cons (chart 803 seeds61 (by decide) b0803_1 b0803_7 b0803_11 b0803_13 b0803_17 b0803_19 b0803_23 b0803_29).property ?_
  refine full_cons (chart 804 seeds61 (by decide) b0804_1 b0804_7 b0804_11 b0804_13 b0804_17 b0804_19 b0804_23 b0804_29).property ?_
  refine full_cons (chart 805 seeds61 (by decide) b0805_1 b0805_7 b0805_11 b0805_13 b0805_17 b0805_19 b0805_23 b0805_29).property ?_
  refine full_cons (chart 806 seeds61 (by decide) b0806_1 b0806_7 b0806_11 b0806_13 b0806_17 b0806_19 b0806_23 b0806_29).property ?_
  refine full_cons (chart 807 seeds61 (by decide) b0807_1 b0807_7 b0807_11 b0807_13 b0807_17 b0807_19 b0807_23 b0807_29).property ?_
  refine full_cons (chart 808 seeds62 (by decide) b0808_1 b0808_7 b0808_11 b0808_13 b0808_17 b0808_19 b0808_23 b0808_29).property ?_
  refine full_cons (chart 809 seeds62 (by decide) b0809_1 b0809_7 b0809_11 b0809_13 b0809_17 b0809_19 b0809_23 b0809_29).property ?_
  refine full_cons (chart 810 seeds62 (by decide) b0810_1 b0810_7 b0810_11 b0810_13 b0810_17 b0810_19 b0810_23 b0810_29).property ?_
  refine full_cons (chart 811 seeds62 (by decide) b0811_1 b0811_7 b0811_11 b0811_13 b0811_17 b0811_19 b0811_23 b0811_29).property ?_
  refine full_cons (chart 812 seeds62 (by decide) b0812_1 b0812_7 b0812_11 b0812_13 b0812_17 b0812_19 b0812_23 b0812_29).property ?_
  refine full_cons (chart 813 seeds62 (by decide) b0813_1 b0813_7 b0813_11 b0813_13 b0813_17 b0813_19 b0813_23 b0813_29).property ?_
  refine full_cons (chart 814 seeds62 (by decide) b0814_1 b0814_7 b0814_11 b0814_13 b0814_17 b0814_19 b0814_23 b0814_29).property ?_
  refine full_cons (chart 815 seeds62 (by decide) b0815_1 b0815_7 b0815_11 b0815_13 b0815_17 b0815_19 b0815_23 b0815_29).property ?_
  refine full_cons (chart 816 seeds62 (by decide) b0816_1 b0816_7 b0816_11 b0816_13 b0816_17 b0816_19 b0816_23 b0816_29).property ?_
  refine full_cons (chart 817 seeds62 (by decide) b0817_1 b0817_7 b0817_11 b0817_13 b0817_17 b0817_19 b0817_23 b0817_29).property ?_
  refine full_cons (chart 818 seeds62 (by decide) b0818_1 b0818_7 b0818_11 b0818_13 b0818_17 b0818_19 b0818_23 b0818_29).property ?_
  refine full_cons (chart 819 seeds62 (by decide) b0819_1 b0819_7 b0819_11 b0819_13 b0819_17 b0819_19 b0819_23 b0819_29).property ?_
  refine full_cons (chart 820 seeds62 (by decide) b0820_1 b0820_7 b0820_11 b0820_13 b0820_17 b0820_19 b0820_23 b0820_29).property ?_
  refine full_cons (chart 821 seeds62 (by decide) b0821_1 b0821_7 b0821_11 b0821_13 b0821_17 b0821_19 b0821_23 b0821_29).property ?_
  refine full_cons (chart 822 seeds62 (by decide) b0822_1 b0822_7 b0822_11 b0822_13 b0822_17 b0822_19 b0822_23 b0822_29).property ?_
  refine full_cons (chart 823 seeds62 (by decide) b0823_1 b0823_7 b0823_11 b0823_13 b0823_17 b0823_19 b0823_23 b0823_29).property ?_
  refine full_cons (chart 824 seeds62 (by decide) b0824_1 b0824_7 b0824_11 b0824_13 b0824_17 b0824_19 b0824_23 b0824_29).property ?_
  refine full_cons (chart 825 seeds62 (by decide) b0825_1 b0825_7 b0825_11 b0825_13 b0825_17 b0825_19 b0825_23 b0825_29).property ?_
  refine full_cons (chart 826 seeds62 (by decide) b0826_1 b0826_7 b0826_11 b0826_13 b0826_17 b0826_19 b0826_23 b0826_29).property ?_
  refine full_cons (chart 827 seeds62 (by decide) b0827_1 b0827_7 b0827_11 b0827_13 b0827_17 b0827_19 b0827_23 b0827_29).property ?_
  refine full_cons (chart 828 seeds62 (by decide) b0828_1 b0828_7 b0828_11 b0828_13 b0828_17 b0828_19 b0828_23 b0828_29).property ?_
  refine full_cons (chart 829 seeds62 (by decide) b0829_1 b0829_7 b0829_11 b0829_13 b0829_17 b0829_19 b0829_23 b0829_29).property ?_
  refine full_cons (chart 830 seeds62 (by decide) b0830_1 b0830_7 b0830_11 b0830_13 b0830_17 b0830_19 b0830_23 b0830_29).property ?_
  refine full_cons (chart 831 seeds62 (by decide) b0831_1 b0831_7 b0831_11 b0831_13 b0831_17 b0831_19 b0831_23 b0831_29).property ?_
  refine full_cons (chart 832 seeds62 (by decide) b0832_1 b0832_7 b0832_11 b0832_13 b0832_17 b0832_19 b0832_23 b0832_29).property ?_
  refine full_cons (chart 833 seeds62 (by decide) b0833_1 b0833_7 b0833_11 b0833_13 b0833_17 b0833_19 b0833_23 b0833_29).property ?_
  refine full_cons (chart 834 seeds62 (by decide) b0834_1 b0834_7 b0834_11 b0834_13 b0834_17 b0834_19 b0834_23 b0834_29).property ?_
  refine full_cons (chart 835 seeds62 (by decide) b0835_1 b0835_7 b0835_11 b0835_13 b0835_17 b0835_19 b0835_23 b0835_29).property ?_
  refine full_cons (chart 836 seeds63 (by decide) b0836_1 b0836_7 b0836_11 b0836_13 b0836_17 b0836_19 b0836_23 b0836_29).property ?_
  refine full_cons (chart 837 seeds63 (by decide) b0837_1 b0837_7 b0837_11 b0837_13 b0837_17 b0837_19 b0837_23 b0837_29).property ?_
  refine full_cons (chart 838 seeds63 (by decide) b0838_1 b0838_7 b0838_11 b0838_13 b0838_17 b0838_19 b0838_23 b0838_29).property ?_
  refine full_cons (chart 839 seeds63 (by decide) b0839_1 b0839_7 b0839_11 b0839_13 b0839_17 b0839_19 b0839_23 b0839_29).property ?_
  trivial

theorem go840 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 800 s)
    (z : Across0840 c s) : Valid c 840 z.out :=
  segment hc runs20 (by decide) hs z

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem runs21 : FullSheets 840 V21 := by
  unfold V21
  refine full_cons (chart 840 seeds63 (by decide) b0840_1 b0840_7 b0840_11 b0840_13 b0840_17 b0840_19 b0840_23 b0840_29).property ?_
  refine full_cons (chart 841 seeds63 (by decide) b0841_1 b0841_7 b0841_11 b0841_13 b0841_17 b0841_19 b0841_23 b0841_29).property ?_
  refine full_cons (chart 842 seeds63 (by decide) b0842_1 b0842_7 b0842_11 b0842_13 b0842_17 b0842_19 b0842_23 b0842_29).property ?_
  refine full_cons (chart 843 seeds63 (by decide) b0843_1 b0843_7 b0843_11 b0843_13 b0843_17 b0843_19 b0843_23 b0843_29).property ?_
  refine full_cons (chart 844 seeds63 (by decide) b0844_1 b0844_7 b0844_11 b0844_13 b0844_17 b0844_19 b0844_23 b0844_29).property ?_
  refine full_cons (chart 845 seeds63 (by decide) b0845_1 b0845_7 b0845_11 b0845_13 b0845_17 b0845_19 b0845_23 b0845_29).property ?_
  refine full_cons (chart 846 seeds63 (by decide) b0846_1 b0846_7 b0846_11 b0846_13 b0846_17 b0846_19 b0846_23 b0846_29).property ?_
  refine full_cons (chart 847 seeds63 (by decide) b0847_1 b0847_7 b0847_11 b0847_13 b0847_17 b0847_19 b0847_23 b0847_29).property ?_
  refine full_cons (chart 848 seeds63 (by decide) b0848_1 b0848_7 b0848_11 b0848_13 b0848_17 b0848_19 b0848_23 b0848_29).property ?_
  refine full_cons (chart 849 seeds63 (by decide) b0849_1 b0849_7 b0849_11 b0849_13 b0849_17 b0849_19 b0849_23 b0849_29).property ?_
  refine full_cons (chart 850 seeds63 (by decide) b0850_1 b0850_7 b0850_11 b0850_13 b0850_17 b0850_19 b0850_23 b0850_29).property ?_
  refine full_cons (chart 851 seeds63 (by decide) b0851_1 b0851_7 b0851_11 b0851_13 b0851_17 b0851_19 b0851_23 b0851_29).property ?_
  refine full_cons (chart 852 seeds63 (by decide) b0852_1 b0852_7 b0852_11 b0852_13 b0852_17 b0852_19 b0852_23 b0852_29).property ?_
  refine full_cons (chart 853 seeds63 (by decide) b0853_1 b0853_7 b0853_11 b0853_13 b0853_17 b0853_19 b0853_23 b0853_29).property ?_
  refine full_cons (chart 854 seeds63 (by decide) b0854_1 b0854_7 b0854_11 b0854_13 b0854_17 b0854_19 b0854_23 b0854_29).property ?_
  refine full_cons (chart 855 seeds63 (by decide) b0855_1 b0855_7 b0855_11 b0855_13 b0855_17 b0855_19 b0855_23 b0855_29).property ?_
  refine full_cons (chart 856 seeds63 (by decide) b0856_1 b0856_7 b0856_11 b0856_13 b0856_17 b0856_19 b0856_23 b0856_29).property ?_
  refine full_cons (chart 857 seeds63 (by decide) b0857_1 b0857_7 b0857_11 b0857_13 b0857_17 b0857_19 b0857_23 b0857_29).property ?_
  refine full_cons (chart 858 seeds63 (by decide) b0858_1 b0858_7 b0858_11 b0858_13 b0858_17 b0858_19 b0858_23 b0858_29).property ?_
  refine full_cons (chart 859 seeds63 (by decide) b0859_1 b0859_7 b0859_11 b0859_13 b0859_17 b0859_19 b0859_23 b0859_29).property ?_
  refine full_cons (chart 860 seeds63 (by decide) b0860_1 b0860_7 b0860_11 b0860_13 b0860_17 b0860_19 b0860_23 b0860_29).property ?_
  refine full_cons (chart 861 seeds63 (by decide) b0861_1 b0861_7 b0861_11 b0861_13 b0861_17 b0861_19 b0861_23 b0861_29).property ?_
  refine full_cons (chart 862 seeds63 (by decide) b0862_1 b0862_7 b0862_11 b0862_13 b0862_17 b0862_19 b0862_23 b0862_29).property ?_
  refine full_cons (chart 863 seeds63 (by decide) b0863_1 b0863_7 b0863_11 b0863_13 b0863_17 b0863_19 b0863_23 b0863_29).property ?_
  refine full_cons (chart 864 seeds63 (by decide) b0864_1 b0864_7 b0864_11 b0864_13 b0864_17 b0864_19 b0864_23 b0864_29).property ?_
  refine full_cons (chart 865 seeds63 (by decide) b0865_1 b0865_7 b0865_11 b0865_13 b0865_17 b0865_19 b0865_23 b0865_29).property ?_
  refine full_cons (chart 866 seeds64 (by decide) b0866_1 b0866_7 b0866_11 b0866_13 b0866_17 b0866_19 b0866_23 b0866_29).property ?_
  refine full_cons (chart 867 seeds64 (by decide) b0867_1 b0867_7 b0867_11 b0867_13 b0867_17 b0867_19 b0867_23 b0867_29).property ?_
  refine full_cons (chart 868 seeds64 (by decide) b0868_1 b0868_7 b0868_11 b0868_13 b0868_17 b0868_19 b0868_23 b0868_29).property ?_
  refine full_cons (chart 869 seeds64 (by decide) b0869_1 b0869_7 b0869_11 b0869_13 b0869_17 b0869_19 b0869_23 b0869_29).property ?_
  refine full_cons (chart 870 seeds64 (by decide) b0870_1 b0870_7 b0870_11 b0870_13 b0870_17 b0870_19 b0870_23 b0870_29).property ?_
  refine full_cons (chart 871 seeds64 (by decide) b0871_1 b0871_7 b0871_11 b0871_13 b0871_17 b0871_19 b0871_23 b0871_29).property ?_
  refine full_cons (chart 872 seeds64 (by decide) b0872_1 b0872_7 b0872_11 b0872_13 b0872_17 b0872_19 b0872_23 b0872_29).property ?_
  refine full_cons (chart 873 seeds64 (by decide) b0873_1 b0873_7 b0873_11 b0873_13 b0873_17 b0873_19 b0873_23 b0873_29).property ?_
  refine full_cons (chart 874 seeds64 (by decide) b0874_1 b0874_7 b0874_11 b0874_13 b0874_17 b0874_19 b0874_23 b0874_29).property ?_
  refine full_cons (chart 875 seeds64 (by decide) b0875_1 b0875_7 b0875_11 b0875_13 b0875_17 b0875_19 b0875_23 b0875_29).property ?_
  refine full_cons (chart 876 seeds64 (by decide) b0876_1 b0876_7 b0876_11 b0876_13 b0876_17 b0876_19 b0876_23 b0876_29).property ?_
  refine full_cons (chart 877 seeds64 (by decide) b0877_1 b0877_7 b0877_11 b0877_13 b0877_17 b0877_19 b0877_23 b0877_29).property ?_
  refine full_cons (chart 878 seeds64 (by decide) b0878_1 b0878_7 b0878_11 b0878_13 b0878_17 b0878_19 b0878_23 b0878_29).property ?_
  refine full_cons (chart 879 seeds64 (by decide) b0879_1 b0879_7 b0879_11 b0879_13 b0879_17 b0879_19 b0879_23 b0879_29).property ?_
  trivial

theorem go880 {c : Cfg} (hc : Sound c) {s : State} (hs : Valid c 840 s)
    (z : Across0880 c s) : Valid c 880 z.out :=
  segment hc runs21 (by decide) hs z

theorem page880q3v1 (hc : Sound c3v1) : Valid c3v1 880 end880q3v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q3v1 hc) end760q3v1) end800q3v1) end840q3v1) end880q3v1
theorem page880q3v2 (hc : Sound c3v2) : Valid c3v2 880 end880q3v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q3v2 hc) end760q3v2) end800q3v2) end840q3v2) end880q3v2
theorem page880q4v1 (hc : Sound c4v1) : Valid c4v1 880 end880q4v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q4v1 hc) end760q4v1) end800q4v1) end840q4v1) end880q4v1
theorem page880q5v1 (hc : Sound c5v1) : Valid c5v1 880 end880q5v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q5v1 hc) end760q5v1) end800q5v1) end840q5v1) end880q5v1
theorem page880q5v2 (hc : Sound c5v2) : Valid c5v2 880 end880q5v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q5v2 hc) end760q5v2) end800q5v2) end840q5v2) end880q5v2
theorem page880q5v3 (hc : Sound c5v3) : Valid c5v3 880 end880q5v3.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q5v3 hc) end760q5v3) end800q5v3) end840q5v3) end880q5v3
theorem page880q5v4 (hc : Sound c5v4) : Valid c5v4 880 end880q5v4.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q5v4 hc) end760q5v4) end800q5v4) end840q5v4) end880q5v4
theorem page880q7v0 (hc : Sound c7v0) : Valid c7v0 880 end880q7v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q7v0 hc) end760q7v0) end800q7v0) end840q7v0) end880q7v0
theorem page880q8v1 (hc : Sound c8v1) : Valid c8v1 880 end880q8v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q8v1 hc) end760q8v1) end800q8v1) end840q8v1) end880q8v1
theorem page880q9v1 (hc : Sound c9v1) : Valid c9v1 880 end880q9v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q9v1 hc) end760q9v1) end800q9v1) end840q9v1) end880q9v1
theorem page880q9v2 (hc : Sound c9v2) : Valid c9v2 880 end880q9v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q9v2 hc) end760q9v2) end800q9v2) end840q9v2) end880q9v2
theorem page880q11v0 (hc : Sound c11v0) : Valid c11v0 880 end880q11v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q11v0 hc) end760q11v0) end800q11v0) end840q11v0) end880q11v0
theorem page880q12v1 (hc : Sound c12v1) : Valid c12v1 880 end880q12v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q12v1 hc) end760q12v1) end800q12v1) end840q12v1) end880q12v1
theorem page880q12v5 (hc : Sound c12v5) : Valid c12v5 880 end880q12v5.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q12v5 hc) end760q12v5) end800q12v5) end840q12v5) end880q12v5
theorem page880q13v0 (hc : Sound c13v0) : Valid c13v0 880 end880q13v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q13v0 hc) end760q13v0) end800q13v0) end840q13v0) end880q13v0
theorem page880q15v1 (hc : Sound c15v1) : Valid c15v1 880 end880q15v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q15v1 hc) end760q15v1) end800q15v1) end840q15v1) end880q15v1
theorem page880q15v2 (hc : Sound c15v2) : Valid c15v2 880 end880q15v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q15v2 hc) end760q15v2) end800q15v2) end840q15v2) end880q15v2
theorem page880q15v4 (hc : Sound c15v4) : Valid c15v4 880 end880q15v4.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q15v4 hc) end760q15v4) end800q15v4) end840q15v4) end880q15v4
theorem page880q15v7 (hc : Sound c15v7) : Valid c15v7 880 end880q15v7.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q15v7 hc) end760q15v7) end800q15v7) end840q15v7) end880q15v7
theorem page880q15v8 (hc : Sound c15v8) : Valid c15v8 880 end880q15v8.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q15v8 hc) end760q15v8) end800q15v8) end840q15v8) end880q15v8
theorem page880q15v11 (hc : Sound c15v11) : Valid c15v11 880 end880q15v11.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q15v11 hc) end760q15v11) end800q15v11) end840q15v11) end880q15v11
theorem page880q15v13 (hc : Sound c15v13) : Valid c15v13 880 end880q15v13.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q15v13 hc) end760q15v13) end800q15v13) end840q15v13) end880q15v13
theorem page880q15v14 (hc : Sound c15v14) : Valid c15v14 880 end880q15v14.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q15v14 hc) end760q15v14) end800q15v14) end840q15v14) end880q15v14
theorem page880q16v1 (hc : Sound c16v1) : Valid c16v1 880 end880q16v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q16v1 hc) end760q16v1) end800q16v1) end840q16v1) end880q16v1
theorem page880q17v0 (hc : Sound c17v0) : Valid c17v0 880 end880q17v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q17v0 hc) end760q17v0) end800q17v0) end840q17v0) end880q17v0
theorem page880q19v0 (hc : Sound c19v0) : Valid c19v0 880 end880q19v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q19v0 hc) end760q19v0) end800q19v0) end840q19v0) end880q19v0
theorem page880q20v1 (hc : Sound c20v1) : Valid c20v1 880 end880q20v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q20v1 hc) end760q20v1) end800q20v1) end840q20v1) end880q20v1
theorem page880q20v3 (hc : Sound c20v3) : Valid c20v3 880 end880q20v3.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q20v3 hc) end760q20v3) end800q20v3) end840q20v3) end880q20v3
theorem page880q20v7 (hc : Sound c20v7) : Valid c20v7 880 end880q20v7.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q20v7 hc) end760q20v7) end800q20v7) end840q20v7) end880q20v7
theorem page880q20v9 (hc : Sound c20v9) : Valid c20v9 880 end880q20v9.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q20v9 hc) end760q20v9) end800q20v9) end840q20v9) end880q20v9
theorem page880q21v1 (hc : Sound c21v1) : Valid c21v1 880 end880q21v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q21v1 hc) end760q21v1) end800q21v1) end840q21v1) end880q21v1
theorem page880q21v2 (hc : Sound c21v2) : Valid c21v2 880 end880q21v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q21v2 hc) end760q21v2) end800q21v2) end840q21v2) end880q21v2
theorem page880q23v0 (hc : Sound c23v0) : Valid c23v0 880 end880q23v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q23v0 hc) end760q23v0) end800q23v0) end840q23v0) end880q23v0
theorem page880q24v1 (hc : Sound c24v1) : Valid c24v1 880 end880q24v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q24v1 hc) end760q24v1) end800q24v1) end840q24v1) end880q24v1
theorem page880q24v5 (hc : Sound c24v5) : Valid c24v5 880 end880q24v5.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q24v5 hc) end760q24v5) end800q24v5) end840q24v5) end880q24v5
theorem page880q25v1 (hc : Sound c25v1) : Valid c25v1 880 end880q25v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q25v1 hc) end760q25v1) end800q25v1) end840q25v1) end880q25v1
theorem page880q25v2 (hc : Sound c25v2) : Valid c25v2 880 end880q25v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q25v2 hc) end760q25v2) end800q25v2) end840q25v2) end880q25v2
theorem page880q25v3 (hc : Sound c25v3) : Valid c25v3 880 end880q25v3.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q25v3 hc) end760q25v3) end800q25v3) end840q25v3) end880q25v3
theorem page880q25v4 (hc : Sound c25v4) : Valid c25v4 880 end880q25v4.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q25v4 hc) end760q25v4) end800q25v4) end840q25v4) end880q25v4
theorem page880q27v1 (hc : Sound c27v1) : Valid c27v1 880 end880q27v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q27v1 hc) end760q27v1) end800q27v1) end840q27v1) end880q27v1
theorem page880q27v2 (hc : Sound c27v2) : Valid c27v2 880 end880q27v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q27v2 hc) end760q27v2) end800q27v2) end840q27v2) end880q27v2
theorem page880q28v1 (hc : Sound c28v1) : Valid c28v1 880 end880q28v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q28v1 hc) end760q28v1) end800q28v1) end840q28v1) end880q28v1
theorem page880q29v0 (hc : Sound c29v0) : Valid c29v0 880 end880q29v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q29v0 hc) end760q29v0) end800q29v0) end840q29v0) end880q29v0
theorem page880q31v0 (hc : Sound c31v0) : Valid c31v0 880 end880q31v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q31v0 hc) end760q31v0) end800q31v0) end840q31v0) end880q31v0
theorem page880q32v1 (hc : Sound c32v1) : Valid c32v1 880 end880q32v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q32v1 hc) end760q32v1) end800q32v1) end840q32v1) end880q32v1
theorem page880q33v1 (hc : Sound c33v1) : Valid c33v1 880 end880q33v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q33v1 hc) end760q33v1) end800q33v1) end840q33v1) end880q33v1
theorem page880q33v2 (hc : Sound c33v2) : Valid c33v2 880 end880q33v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q33v2 hc) end760q33v2) end800q33v2) end840q33v2) end880q33v2
theorem page880q35v1 (hc : Sound c35v1) : Valid c35v1 880 end880q35v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q35v1 hc) end760q35v1) end800q35v1) end840q35v1) end880q35v1
theorem page880q35v2 (hc : Sound c35v2) : Valid c35v2 880 end880q35v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q35v2 hc) end760q35v2) end800q35v2) end840q35v2) end880q35v2
theorem page880q35v3 (hc : Sound c35v3) : Valid c35v3 880 end880q35v3.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q35v3 hc) end760q35v3) end800q35v3) end840q35v3) end880q35v3
theorem page880q35v4 (hc : Sound c35v4) : Valid c35v4 880 end880q35v4.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q35v4 hc) end760q35v4) end800q35v4) end840q35v4) end880q35v4
theorem page880q36v1 (hc : Sound c36v1) : Valid c36v1 880 end880q36v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q36v1 hc) end760q36v1) end800q36v1) end840q36v1) end880q36v1
theorem page880q36v5 (hc : Sound c36v5) : Valid c36v5 880 end880q36v5.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q36v5 hc) end760q36v5) end800q36v5) end840q36v5) end880q36v5
theorem page880q37v0 (hc : Sound c37v0) : Valid c37v0 880 end880q37v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q37v0 hc) end760q37v0) end800q37v0) end840q37v0) end880q37v0
theorem page880q39v1 (hc : Sound c39v1) : Valid c39v1 880 end880q39v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q39v1 hc) end760q39v1) end800q39v1) end840q39v1) end880q39v1
theorem page880q39v2 (hc : Sound c39v2) : Valid c39v2 880 end880q39v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q39v2 hc) end760q39v2) end800q39v2) end840q39v2) end880q39v2
theorem page880q40v1 (hc : Sound c40v1) : Valid c40v1 880 end880q40v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q40v1 hc) end760q40v1) end800q40v1) end840q40v1) end880q40v1
theorem page880q40v3 (hc : Sound c40v3) : Valid c40v3 880 end880q40v3.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q40v3 hc) end760q40v3) end800q40v3) end840q40v3) end880q40v3
theorem page880q40v7 (hc : Sound c40v7) : Valid c40v7 880 end880q40v7.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q40v7 hc) end760q40v7) end800q40v7) end840q40v7) end880q40v7
theorem page880q40v9 (hc : Sound c40v9) : Valid c40v9 880 end880q40v9.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q40v9 hc) end760q40v9) end800q40v9) end840q40v9) end880q40v9
theorem page880q41v0 (hc : Sound c41v0) : Valid c41v0 880 end880q41v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q41v0 hc) end760q41v0) end800q41v0) end840q41v0) end880q41v0
theorem page880q43v0 (hc : Sound c43v0) : Valid c43v0 880 end880q43v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q43v0 hc) end760q43v0) end800q43v0) end840q43v0) end880q43v0
theorem page880q44v1 (hc : Sound c44v1) : Valid c44v1 880 end880q44v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q44v1 hc) end760q44v1) end800q44v1) end840q44v1) end880q44v1
theorem page880q45v1 (hc : Sound c45v1) : Valid c45v1 880 end880q45v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q45v1 hc) end760q45v1) end800q45v1) end840q45v1) end880q45v1
theorem page880q45v2 (hc : Sound c45v2) : Valid c45v2 880 end880q45v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q45v2 hc) end760q45v2) end800q45v2) end840q45v2) end880q45v2
theorem page880q45v4 (hc : Sound c45v4) : Valid c45v4 880 end880q45v4.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q45v4 hc) end760q45v4) end800q45v4) end840q45v4) end880q45v4
theorem page880q45v7 (hc : Sound c45v7) : Valid c45v7 880 end880q45v7.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q45v7 hc) end760q45v7) end800q45v7) end840q45v7) end880q45v7
theorem page880q45v8 (hc : Sound c45v8) : Valid c45v8 880 end880q45v8.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q45v8 hc) end760q45v8) end800q45v8) end840q45v8) end880q45v8
theorem page880q45v11 (hc : Sound c45v11) : Valid c45v11 880 end880q45v11.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q45v11 hc) end760q45v11) end800q45v11) end840q45v11) end880q45v11
theorem page880q45v13 (hc : Sound c45v13) : Valid c45v13 880 end880q45v13.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q45v13 hc) end760q45v13) end800q45v13) end840q45v13) end880q45v13
theorem page880q45v14 (hc : Sound c45v14) : Valid c45v14 880 end880q45v14.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q45v14 hc) end760q45v14) end800q45v14) end840q45v14) end880q45v14
theorem page880q47v0 (hc : Sound c47v0) : Valid c47v0 880 end880q47v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q47v0 hc) end760q47v0) end800q47v0) end840q47v0) end880q47v0
theorem page880q48v1 (hc : Sound c48v1) : Valid c48v1 880 end880q48v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q48v1 hc) end760q48v1) end800q48v1) end840q48v1) end880q48v1
theorem page880q48v5 (hc : Sound c48v5) : Valid c48v5 880 end880q48v5.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q48v5 hc) end760q48v5) end800q48v5) end840q48v5) end880q48v5
theorem page880q49v0 (hc : Sound c49v0) : Valid c49v0 880 end880q49v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q49v0 hc) end760q49v0) end800q49v0) end840q49v0) end880q49v0
theorem page880q51v1 (hc : Sound c51v1) : Valid c51v1 880 end880q51v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q51v1 hc) end760q51v1) end800q51v1) end840q51v1) end880q51v1
theorem page880q51v2 (hc : Sound c51v2) : Valid c51v2 880 end880q51v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q51v2 hc) end760q51v2) end800q51v2) end840q51v2) end880q51v2
theorem page880q52v1 (hc : Sound c52v1) : Valid c52v1 880 end880q52v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q52v1 hc) end760q52v1) end800q52v1) end840q52v1) end880q52v1
theorem page880q53v0 (hc : Sound c53v0) : Valid c53v0 880 end880q53v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q53v0 hc) end760q53v0) end800q53v0) end840q53v0) end880q53v0
theorem page880q55v1 (hc : Sound c55v1) : Valid c55v1 880 end880q55v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q55v1 hc) end760q55v1) end800q55v1) end840q55v1) end880q55v1
theorem page880q55v2 (hc : Sound c55v2) : Valid c55v2 880 end880q55v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q55v2 hc) end760q55v2) end800q55v2) end840q55v2) end880q55v2
theorem page880q55v3 (hc : Sound c55v3) : Valid c55v3 880 end880q55v3.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q55v3 hc) end760q55v3) end800q55v3) end840q55v3) end880q55v3
theorem page880q55v4 (hc : Sound c55v4) : Valid c55v4 880 end880q55v4.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q55v4 hc) end760q55v4) end800q55v4) end840q55v4) end880q55v4
theorem page880q56v1 (hc : Sound c56v1) : Valid c56v1 880 end880q56v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q56v1 hc) end760q56v1) end800q56v1) end840q56v1) end880q56v1
theorem page880q57v1 (hc : Sound c57v1) : Valid c57v1 880 end880q57v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q57v1 hc) end760q57v1) end800q57v1) end840q57v1) end880q57v1
theorem page880q57v2 (hc : Sound c57v2) : Valid c57v2 880 end880q57v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q57v2 hc) end760q57v2) end800q57v2) end840q57v2) end880q57v2
theorem page880q59v0 (hc : Sound c59v0) : Valid c59v0 880 end880q59v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q59v0 hc) end760q59v0) end800q59v0) end840q59v0) end880q59v0
theorem page880q60v1 (hc : Sound c60v1) : Valid c60v1 880 end880q60v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q60v1 hc) end760q60v1) end800q60v1) end840q60v1) end880q60v1
theorem page880q60v7 (hc : Sound c60v7) : Valid c60v7 880 end880q60v7.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q60v7 hc) end760q60v7) end800q60v7) end840q60v7) end880q60v7
theorem page880q60v11 (hc : Sound c60v11) : Valid c60v11 880 end880q60v11.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q60v11 hc) end760q60v11) end800q60v11) end840q60v11) end880q60v11
theorem page880q60v13 (hc : Sound c60v13) : Valid c60v13 880 end880q60v13.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q60v13 hc) end760q60v13) end800q60v13) end840q60v13) end880q60v13
theorem page880q60v17 (hc : Sound c60v17) : Valid c60v17 880 end880q60v17.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q60v17 hc) end760q60v17) end800q60v17) end840q60v17) end880q60v17
theorem page880q60v19 (hc : Sound c60v19) : Valid c60v19 880 end880q60v19.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q60v19 hc) end760q60v19) end800q60v19) end840q60v19) end880q60v19
theorem page880q60v23 (hc : Sound c60v23) : Valid c60v23 880 end880q60v23.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q60v23 hc) end760q60v23) end800q60v23) end840q60v23) end880q60v23
theorem page880q60v29 (hc : Sound c60v29) : Valid c60v29 880 end880q60v29.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q60v29 hc) end760q60v29) end800q60v29) end840q60v29) end880q60v29
theorem page880q61v0 (hc : Sound c61v0) : Valid c61v0 880 end880q61v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q61v0 hc) end760q61v0) end800q61v0) end840q61v0) end880q61v0
theorem page880q63v1 (hc : Sound c63v1) : Valid c63v1 880 end880q63v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q63v1 hc) end760q63v1) end800q63v1) end840q63v1) end880q63v1
theorem page880q63v2 (hc : Sound c63v2) : Valid c63v2 880 end880q63v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q63v2 hc) end760q63v2) end800q63v2) end840q63v2) end880q63v2
theorem page880q64v1 (hc : Sound c64v1) : Valid c64v1 880 end880q64v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q64v1 hc) end760q64v1) end800q64v1) end840q64v1) end880q64v1
theorem page880q65v1 (hc : Sound c65v1) : Valid c65v1 880 end880q65v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q65v1 hc) end760q65v1) end800q65v1) end840q65v1) end880q65v1
theorem page880q65v2 (hc : Sound c65v2) : Valid c65v2 880 end880q65v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q65v2 hc) end760q65v2) end800q65v2) end840q65v2) end880q65v2
theorem page880q65v3 (hc : Sound c65v3) : Valid c65v3 880 end880q65v3.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q65v3 hc) end760q65v3) end800q65v3) end840q65v3) end880q65v3
theorem page880q65v4 (hc : Sound c65v4) : Valid c65v4 880 end880q65v4.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q65v4 hc) end760q65v4) end800q65v4) end840q65v4) end880q65v4
theorem page880q67v0 (hc : Sound c67v0) : Valid c67v0 880 end880q67v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q67v0 hc) end760q67v0) end800q67v0) end840q67v0) end880q67v0
theorem page880q68v1 (hc : Sound c68v1) : Valid c68v1 880 end880q68v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q68v1 hc) end760q68v1) end800q68v1) end840q68v1) end880q68v1
theorem page880q69v1 (hc : Sound c69v1) : Valid c69v1 880 end880q69v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q69v1 hc) end760q69v1) end800q69v1) end840q69v1) end880q69v1
theorem page880q69v2 (hc : Sound c69v2) : Valid c69v2 880 end880q69v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q69v2 hc) end760q69v2) end800q69v2) end840q69v2) end880q69v2
theorem page880q71v0 (hc : Sound c71v0) : Valid c71v0 880 end880q71v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q71v0 hc) end760q71v0) end800q71v0) end840q71v0) end880q71v0
theorem page880q72v1 (hc : Sound c72v1) : Valid c72v1 880 end880q72v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q72v1 hc) end760q72v1) end800q72v1) end840q72v1) end880q72v1
theorem page880q72v5 (hc : Sound c72v5) : Valid c72v5 880 end880q72v5.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q72v5 hc) end760q72v5) end800q72v5) end840q72v5) end880q72v5
theorem page880q73v0 (hc : Sound c73v0) : Valid c73v0 880 end880q73v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q73v0 hc) end760q73v0) end800q73v0) end840q73v0) end880q73v0
theorem page880q75v1 (hc : Sound c75v1) : Valid c75v1 880 end880q75v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q75v1 hc) end760q75v1) end800q75v1) end840q75v1) end880q75v1
theorem page880q75v2 (hc : Sound c75v2) : Valid c75v2 880 end880q75v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q75v2 hc) end760q75v2) end800q75v2) end840q75v2) end880q75v2
theorem page880q75v4 (hc : Sound c75v4) : Valid c75v4 880 end880q75v4.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q75v4 hc) end760q75v4) end800q75v4) end840q75v4) end880q75v4
theorem page880q75v7 (hc : Sound c75v7) : Valid c75v7 880 end880q75v7.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q75v7 hc) end760q75v7) end800q75v7) end840q75v7) end880q75v7
theorem page880q75v8 (hc : Sound c75v8) : Valid c75v8 880 end880q75v8.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q75v8 hc) end760q75v8) end800q75v8) end840q75v8) end880q75v8
theorem page880q75v11 (hc : Sound c75v11) : Valid c75v11 880 end880q75v11.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q75v11 hc) end760q75v11) end800q75v11) end840q75v11) end880q75v11
theorem page880q75v13 (hc : Sound c75v13) : Valid c75v13 880 end880q75v13.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q75v13 hc) end760q75v13) end800q75v13) end840q75v13) end880q75v13
theorem page880q75v14 (hc : Sound c75v14) : Valid c75v14 880 end880q75v14.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q75v14 hc) end760q75v14) end800q75v14) end840q75v14) end880q75v14
theorem page880q76v1 (hc : Sound c76v1) : Valid c76v1 880 end880q76v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q76v1 hc) end760q76v1) end800q76v1) end840q76v1) end880q76v1
theorem page880q77v0 (hc : Sound c77v0) : Valid c77v0 880 end880q77v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q77v0 hc) end760q77v0) end800q77v0) end840q77v0) end880q77v0
theorem page880q79v0 (hc : Sound c79v0) : Valid c79v0 880 end880q79v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q79v0 hc) end760q79v0) end800q79v0) end840q79v0) end880q79v0
theorem page880q80v1 (hc : Sound c80v1) : Valid c80v1 880 end880q80v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q80v1 hc) end760q80v1) end800q80v1) end840q80v1) end880q80v1
theorem page880q80v3 (hc : Sound c80v3) : Valid c80v3 880 end880q80v3.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q80v3 hc) end760q80v3) end800q80v3) end840q80v3) end880q80v3
theorem page880q80v7 (hc : Sound c80v7) : Valid c80v7 880 end880q80v7.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q80v7 hc) end760q80v7) end800q80v7) end840q80v7) end880q80v7
theorem page880q80v9 (hc : Sound c80v9) : Valid c80v9 880 end880q80v9.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q80v9 hc) end760q80v9) end800q80v9) end840q80v9) end880q80v9
theorem page880q81v1 (hc : Sound c81v1) : Valid c81v1 880 end880q81v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q81v1 hc) end760q81v1) end800q81v1) end840q81v1) end880q81v1
theorem page880q81v2 (hc : Sound c81v2) : Valid c81v2 880 end880q81v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q81v2 hc) end760q81v2) end800q81v2) end840q81v2) end880q81v2
theorem page880q83v0 (hc : Sound c83v0) : Valid c83v0 880 end880q83v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q83v0 hc) end760q83v0) end800q83v0) end840q83v0) end880q83v0
theorem page880q84v1 (hc : Sound c84v1) : Valid c84v1 880 end880q84v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q84v1 hc) end760q84v1) end800q84v1) end840q84v1) end880q84v1
theorem page880q84v5 (hc : Sound c84v5) : Valid c84v5 880 end880q84v5.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q84v5 hc) end760q84v5) end800q84v5) end840q84v5) end880q84v5
theorem page880q85v1 (hc : Sound c85v1) : Valid c85v1 880 end880q85v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q85v1 hc) end760q85v1) end800q85v1) end840q85v1) end880q85v1
theorem page880q85v2 (hc : Sound c85v2) : Valid c85v2 880 end880q85v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q85v2 hc) end760q85v2) end800q85v2) end840q85v2) end880q85v2
theorem page880q85v3 (hc : Sound c85v3) : Valid c85v3 880 end880q85v3.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q85v3 hc) end760q85v3) end800q85v3) end840q85v3) end880q85v3
theorem page880q85v4 (hc : Sound c85v4) : Valid c85v4 880 end880q85v4.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q85v4 hc) end760q85v4) end800q85v4) end840q85v4) end880q85v4
theorem page880q87v1 (hc : Sound c87v1) : Valid c87v1 880 end880q87v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q87v1 hc) end760q87v1) end800q87v1) end840q87v1) end880q87v1
theorem page880q87v2 (hc : Sound c87v2) : Valid c87v2 880 end880q87v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q87v2 hc) end760q87v2) end800q87v2) end840q87v2) end880q87v2
theorem page880q88v1 (hc : Sound c88v1) : Valid c88v1 880 end880q88v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q88v1 hc) end760q88v1) end800q88v1) end840q88v1) end880q88v1
theorem page880q89v0 (hc : Sound c89v0) : Valid c89v0 880 end880q89v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q89v0 hc) end760q89v0) end800q89v0) end840q89v0) end880q89v0
theorem page880q91v0 (hc : Sound c91v0) : Valid c91v0 880 end880q91v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q91v0 hc) end760q91v0) end800q91v0) end840q91v0) end880q91v0
theorem page880q92v1 (hc : Sound c92v1) : Valid c92v1 880 end880q92v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q92v1 hc) end760q92v1) end800q92v1) end840q92v1) end880q92v1
theorem page880q93v1 (hc : Sound c93v1) : Valid c93v1 880 end880q93v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q93v1 hc) end760q93v1) end800q93v1) end840q93v1) end880q93v1
theorem page880q93v2 (hc : Sound c93v2) : Valid c93v2 880 end880q93v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q93v2 hc) end760q93v2) end800q93v2) end840q93v2) end880q93v2
theorem page880q95v1 (hc : Sound c95v1) : Valid c95v1 880 end880q95v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q95v1 hc) end760q95v1) end800q95v1) end840q95v1) end880q95v1
theorem page880q95v2 (hc : Sound c95v2) : Valid c95v2 880 end880q95v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q95v2 hc) end760q95v2) end800q95v2) end840q95v2) end880q95v2
theorem page880q95v3 (hc : Sound c95v3) : Valid c95v3 880 end880q95v3.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q95v3 hc) end760q95v3) end800q95v3) end840q95v3) end880q95v3
theorem page880q95v4 (hc : Sound c95v4) : Valid c95v4 880 end880q95v4.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q95v4 hc) end760q95v4) end800q95v4) end840q95v4) end880q95v4
theorem page880q96v1 (hc : Sound c96v1) : Valid c96v1 880 end880q96v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q96v1 hc) end760q96v1) end800q96v1) end840q96v1) end880q96v1
theorem page880q96v5 (hc : Sound c96v5) : Valid c96v5 880 end880q96v5.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q96v5 hc) end760q96v5) end800q96v5) end840q96v5) end880q96v5
theorem page880q97v0 (hc : Sound c97v0) : Valid c97v0 880 end880q97v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q97v0 hc) end760q97v0) end800q97v0) end840q97v0) end880q97v0
theorem page880q99v1 (hc : Sound c99v1) : Valid c99v1 880 end880q99v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q99v1 hc) end760q99v1) end800q99v1) end840q99v1) end880q99v1
theorem page880q99v2 (hc : Sound c99v2) : Valid c99v2 880 end880q99v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q99v2 hc) end760q99v2) end800q99v2) end840q99v2) end880q99v2
theorem page880q100v1 (hc : Sound c100v1) : Valid c100v1 880 end880q100v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q100v1 hc) end760q100v1) end800q100v1) end840q100v1) end880q100v1
theorem page880q100v3 (hc : Sound c100v3) : Valid c100v3 880 end880q100v3.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q100v3 hc) end760q100v3) end800q100v3) end840q100v3) end880q100v3
theorem page880q100v7 (hc : Sound c100v7) : Valid c100v7 880 end880q100v7.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q100v7 hc) end760q100v7) end800q100v7) end840q100v7) end880q100v7
theorem page880q100v9 (hc : Sound c100v9) : Valid c100v9 880 end880q100v9.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q100v9 hc) end760q100v9) end800q100v9) end840q100v9) end880q100v9
theorem page880q101v0 (hc : Sound c101v0) : Valid c101v0 880 end880q101v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q101v0 hc) end760q101v0) end800q101v0) end840q101v0) end880q101v0
theorem page880q103v0 (hc : Sound c103v0) : Valid c103v0 880 end880q103v0.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q103v0 hc) end760q103v0) end800q103v0) end840q103v0) end880q103v0
theorem page880q104v1 (hc : Sound c104v1) : Valid c104v1 880 end880q104v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q104v1 hc) end760q104v1) end800q104v1) end840q104v1) end880q104v1
theorem page880q105v1 (hc : Sound c105v1) : Valid c105v1 880 end880q105v1.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q105v1 hc) end760q105v1) end800q105v1) end840q105v1) end880q105v1
theorem page880q105v2 (hc : Sound c105v2) : Valid c105v2 880 end880q105v2.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q105v2 hc) end760q105v2) end800q105v2) end840q105v2) end880q105v2
theorem page880q105v4 (hc : Sound c105v4) : Valid c105v4 880 end880q105v4.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q105v4 hc) end760q105v4) end800q105v4) end840q105v4) end880q105v4
theorem page880q105v7 (hc : Sound c105v7) : Valid c105v7 880 end880q105v7.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q105v7 hc) end760q105v7) end800q105v7) end840q105v7) end880q105v7
theorem page880q105v8 (hc : Sound c105v8) : Valid c105v8 880 end880q105v8.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q105v8 hc) end760q105v8) end800q105v8) end840q105v8) end880q105v8
theorem page880q105v11 (hc : Sound c105v11) : Valid c105v11 880 end880q105v11.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q105v11 hc) end760q105v11) end800q105v11) end840q105v11) end880q105v11
theorem page880q105v13 (hc : Sound c105v13) : Valid c105v13 880 end880q105v13.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q105v13 hc) end760q105v13) end800q105v13) end840q105v13) end880q105v13
theorem page880q105v14 (hc : Sound c105v14) : Valid c105v14 880 end880q105v14.out :=
  go880 hc (go840 hc (go800 hc (go760 hc (page720q105v14 hc) end760q105v14) end800q105v14) end840q105v14) end880q105v14

end
end G018Weave
